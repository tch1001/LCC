/-
  A linker and loader for expanded programs.

  `load` gives every definition an address, lowers the code to machine words,
  writes code, constants and data into memory and returns the state in which
  `main` starts. The proof has two parts: data correspond to `Genv.init_mem`
  by construction (`Data.lean`), and that the words of the code are where
  they belong is read back from the finished memory.

  The stack may also be elsewhere, for example where an operating system puts
  it: `Launch` describes all states in which the loaded program may start.
-/
import LCC.AArch64.Machine.Data

namespace LCC.AArch64.Machine
open Asm

/-! ## Addresses -/

def plan (p : Asm.Program) (align : Ident → Nat) (lo data : Nat) : Cursor := (Cursor.start align lo data).addAll p.prog_defs

/-- The end of the variables, which is where a stack may begin. -/
def Cursor.top (c : Cursor) : Nat := alignUp c.data 16

/-- The stack block is allocated after all definitions. Its address is `q`. -/
def placeAt (c : Cursor) (q : Address) : Place := fun b => if b = c.next then some q else PTree.get b c.places

/-- By default the stack is behind the data. -/
def placeOf (c : Cursor) : Place := placeAt c (BitVec.ofNat 64 c.top)

/-- Constants with their addresses. -/
abbrev Constants := List ((Bool × BitVec 64) × Address)

def imageOf (ge : Genv) (A : Place) (lits : Constants) (stub : ExternalFunction → List Word) : Image where
  address id := (LCC.Genv.find_symbol ge id).bind A
  literal dbl bits := (lits.find? (·.1 == (dbl, bits))).map (·.2)
  stub

def functions (ge : Genv) : List (Block × Function) :=
  (PTree.elements ge.genv_defs).filterMap fun
    | (b, .Gfun (.Internal f)) => some (b, f)
    | _ => none

def externals (ge : Genv) : List (Block × ExternalFunction) :=
  (PTree.elements ge.genv_defs).filterMap fun
    | (b, .Gfun (.External ef)) => some (b, ef)
    | _ => none

structure Loading where
  image : Image
  /-- Addresses of the library functions. -/
  entries : List (Address × ExternalFunction)
  /-- Code and constants lie from `lo` to `mid`, variables from `data` to
      `limit`. -/
  lo : Nat
  mid : Nat
  data : Nat
  limit : Nat
  start : MState

/-- Rights of a loaded program with `size` bytes of stack below `sp`. -/
def Loading.zones (r : Loading) (size : Nat) (sp : Address) : Zones where
  readable x := r.lo ≤ x.toNat ∧ x.toNat < r.mid ∨ r.data ≤ x.toNat ∧ x.toNat < r.limit ∨
    sp.toNat ≤ x.toNat + size ∧ x.toNat < sp.toNat
  writable x := r.data ≤ x.toNat ∧ x.toNat < r.limit ∨ sp.toNat ≤ x.toNat + size ∧ x.toNat < sp.toNat
  executable x := r.lo ≤ x.toNat ∧ x.toNat < r.mid

/-- Rights for the program text only. -/
def textZones (lo mid : Nat) : Zones := ⟨Reserved lo mid, fun x => ¬ Reserved lo mid x, Reserved lo mid⟩

theorem textZones_fixed {lo mid : Nat} {x : Address} : (textZones lo mid).fixed x ↔ Reserved lo mid x := Classical.not_not

theorem Loading.text {r : Loading} {size : Nat} {sp x : Address} (h : Reserved r.lo r.mid x) : (r.zones size sp).readable x := .inl h

def Loading.entry (r : Loading) (a : Address) : Option ExternalFunction := (r.entries.find? (·.1 == a)).map (·.2)

/-! ## Checks on the finished memory -/

def holdsCode (mem : Memory) : Address → List Inst → Bool
  | _, [] => true
  | pc, x :: l => BitVec.ofNat 32 (readBytes mem pc 4) == x.encode && holdsCode mem (pc + 4) l

def checkFunction (r : Loading) (f : Function) (base : Address) : Bool :=
  let size := Expand.bytes f.fn_code
  base.toNat % 4 == 0 && checkCode f.fn_code && decide (r.lo ≤ base.toNat) && decide (base.toNat + size ≤ r.mid) &&
    (match lowerCode (r.image.env f base) base f.fn_code with
      | some out => holdsCode r.start.mem base out
      | none => false) &&
    r.entries.all fun (a, _) => !(decide (base.toNat ≤ a.toNat) && decide (a.toNat < base.toNat + size))

def holdsWords (mem : Memory) : Address → List Word → Bool
  | _, [] => true
  | pc, x :: l => BitVec.ofNat 32 (readBytes mem pc 4) == x && holdsWords mem (pc + 4) l

def checkStub (r : Loading) (a : Address) (l : List Word) : Bool :=
  a.toNat % 4 == 0 && decide (r.lo ≤ a.toNat) && decide (a.toNat + 4 * l.length ≤ r.mid) && holdsWords r.start.mem a l

def checkConstant (r : Loading) : (Bool × BitVec 64) × Address → Bool
  | ((dbl, bits), a) =>
    let size := if dbl then 8 else 4
    BitVec.ofNat 64 (readBytes r.start.mem a size) == bits && decide (r.lo ≤ a.toNat) && decide (a.toNat + size ≤ r.mid)

def checkWorld (r : Loading) (ge : Genv) (A : Place) (lits : Constants) : Bool :=
  (functions ge).all (fun (b, f) => (A b).any (checkFunction r f)) &&
  (externals ge).all (fun (b, ef) => (A b).any fun a => decide (a.toNat < r.mid) && decide (r.entry a = some ef) &&
    checkStub r a (r.image.stub ef)) &&
  lits.all (checkConstant r) &&
  ((functions ge).all (fun (_, f) => !f.fn_code.any volatileAccess) ||
    (PTree.elements ge.genv_defs).all fun | (_, .Gvar v) => !v.gvar_volatile | _ => true)

/-! ## Loading -/

/-- The program with its code already in `t₀`. -/
def build (p : Asm.Program) (align : Ident → Nat) (lo mid data size : Nat) (lits : Constants) (stub : ExternalFunction → List Word)
    (t₀ : Table) : Option Loading :=
  let ge := LCC.Genv.globalenv p
  let c := plan p align lo data
  let A := placeOf c
  let img := imageOf ge A lits stub
  (img.address p.prog_main).bind fun main =>
  (storeData A ge t₀ (.start align lo data) p.prog_defs).bind fun t =>
    let r : Loading :=
      { image := img, entries := (externals ge).filterMap fun (b, ef) => (A b).map (·, ef), lo, mid, data, limit := c.top
        start := { x := fun _ => 0, sp := BitVec.ofNat 64 (c.top + size), pc := main, d := fun _ => 0
                   flags := ⟨false, false, false, false⟩, mem := look t } }
    if 0 < lo ∧ lo ≤ mid ∧ mid ≤ data ∧ c.code ≤ mid ∧ c.top + size < 2 ^ 64 ∧ c.top % 16 = 0 ∧ size % 16 = 0 ∧
        checkWorld r ge A lits = true then some r
    else none

def constantOf : Instruction → Option (Bool × BitVec 64)
  | .Pfmovimmd _ f =>
    let bits := Float.to_bits f
    if Expand.fmovImmediate64 bits then none else some (true, bits)
  | .Pfmovimms _ f =>
    let bits := Float32'.to_bits f
    if Expand.fmovImmediate32 bits then none else some (false, bits.setWidth 64)
  | _ => none

def storeWords (t : Table) (pc : Address) : List Word → Table
  | [] => t
  | x :: l => storeWords (put t pc 4 (x.setWidth 64)) (pc + 4) l

def storeCode (t : Table) (pc : Address) : List Inst → Table
  | [] => t
  | x :: l => storeCode (put t pc 4 (x.encode.setWidth 64)) (pc + 4) l

/-- Space between constants and variables: a page of 64 KiB, so that they can
    have different permissions. -/
def gap : Nat := 0x10000

/-- Load `p` from address `lo` on, with `size` bytes of stack. Library functions
    get the code `stub`, of at most sixteen words. The variable `id` gets an
    address that is a multiple of `align id`. -/
def load (p : Asm.Program) (align : Ident → Nat) (lo size : Nat) (stub : ExternalFunction → List Word := fun _ => []) :
    Option Loading :=
  let ge := LCC.Genv.globalenv p
  let fns := functions ge
  let codeEnd := (plan p align lo 0).code
  let constants := (fns.flatMap fun (_, f) => f.fn_code.filterMap constantOf).eraseDups
  let lits : Constants := constants.zipIdx.map fun (x, k) => (x, BitVec.ofNat 64 (codeEnd + 8 * k))
  let mid := after codeEnd (8 * lits.length)
  let A := placeOf (plan p align lo (mid + gap))
  let img := imageOf ge A lits stub
  let t₀ := lits.foldl (fun t ((dbl, bits), a) => put t a (if dbl then 8 else 4) bits) (∅ : Table)
  let t₀ := (externals ge).foldl (fun t (b, ef) => ((A b).map (storeWords t · (stub ef))).getD t) t₀
  (fns.foldlM (fun t (b, f) => (A b).bind fun base =>
      (lowerCode (img.env f base) base f.fn_code).map (storeCode t base)) t₀).bind
    (build p align lo mid (mid + gap) size lits stub)

/-! ## Correctness -/

variable {p : Asm.Program} {lo mid data size : Nat} {lits : Constants} {stub : ExternalFunction → List Word} {t₀ : Table} {r : Loading} {ge : Genv} {A : Place} {lib : Library}
  {align : Ident → Nat}

theorem holdsCode_ok {mem : Memory} {l : List Inst} {pc : Address} (h : holdsCode mem pc l = true) : Holds mem pc l := by
  induction l generalizing pc with
  | nil => intro k x hx; simp at hx
  | cons y l ih =>
    simp only [holdsCode, Bool.and_eq_true, beq_iff_eq] at h
    intro k x hx
    cases k with
    | zero => cases hx; simpa using h.1
    | succ k =>
      have := ih h.2 k x (by simpa using hx)
      rwa [show pc + 4 + BitVec.ofNat 64 (4 * k) = pc + BitVec.ofNat 64 (4 * (k + 1)) by
        rw [BitVec.add_assoc, show 4 * (k + 1) = 4 + 4 * k by omega, BitVec.ofNat_add]; rfl] at this

theorem add_toNat {a : Address} {k size mid : Nat} (h : a.toNat + size ≤ mid) (lt : k < size) (small : mid < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem checkFunction_ok {f : Function} {base : Address} (h : checkFunction r f base = true) (pos : 0 < r.lo)
    (small : r.mid < 2 ^ 64) : Placed (textZones r.lo r.mid) r.image r.entry r.start.mem f base := by
  simp only [checkFunction, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨al, check⟩, lower⟩, upper⟩, code⟩, own⟩ := h
  have text : ∀ k, k < Expand.bytes f.fn_code → Reserved r.lo r.mid (base + BitVec.ofNat 64 k) := by
    intro k hk
    rw [Reserved, add_toNat upper hk small]
    omega
  refine ⟨al, check, ?_, fun k hk => textZones_fixed.mpr (text k hk), text, ?_⟩
  · split at code
    · exact ⟨_, by assumption, holdsCode_ok code⟩
    · contradiction
  · intro k hk
    have e := add_toNat upper hk small
    unfold Loading.entry
    rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro x hx eq
    have := List.all_eq_true.mp own x hx
    rw [eq_of_beq eq, e] at this
    simp at this
    omega

theorem holdsWords_ok {mem : Memory} {l : List Word} {pc : Address} (h : holdsWords mem pc l = true) (k : Nat) (x : Word)
    (hx : l[k]? = some x) : BitVec.ofNat 32 (readBytes mem (pc + BitVec.ofNat 64 (4 * k)) 4) = x := by
  induction l generalizing pc k with
  | nil => simp at hx
  | cons y l ih =>
    simp only [holdsWords, Bool.and_eq_true, beq_iff_eq] at h
    cases k with
    | zero => cases hx; simpa using h.1
    | succ k =>
      have := ih h.2 k (by simpa using hx)
      rwa [show pc + 4 + BitVec.ofNat 64 (4 * k) = pc + BitVec.ofNat 64 (4 * (k + 1)) by
        rw [BitVec.add_assoc, show 4 * (k + 1) = 4 + 4 * k by omega, BitVec.ofNat_add]; rfl] at this

theorem checkStub_ok {a : Address} {l : List Word} (h : checkStub r a l = true) (pos : 0 < r.lo) (small : r.mid < 2 ^ 64) :
    Stub (textZones r.lo r.mid) r.start.mem a l := by
  simp only [checkStub, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨al, lower⟩, upper⟩, words⟩ := h
  have text : ∀ k, k < 4 * l.length → Reserved r.lo r.mid (a + BitVec.ofNat 64 k) := by
    intro k hk
    rw [Reserved, add_toNat upper hk small]
    omega
  refine ⟨holdsWords_ok words, fun k hk => ?_, fun k hk => textZones_fixed.mpr (text k hk), text⟩
  · have e := add_toNat (k := 4 * k) upper (by omega) small
    omega

theorem mem_functions {b : Block} {f : Function} (h : LCC.Genv.find_funct_ptr ge b = some (.Internal f)) : (b, f) ∈ functions ge :=
  List.mem_filterMap.mpr ⟨_, PTree.elements_correct _ _ _ (LCC.Genv.find_funct_ptr_iff.mp h), rfl⟩

theorem mem_externals {b : Block} {ef : ExternalFunction} (h : LCC.Genv.find_funct_ptr ge b = some (.External ef)) :
    (b, ef) ∈ externals ge :=
  List.mem_filterMap.mpr ⟨_, PTree.elements_correct _ _ _ (LCC.Genv.find_funct_ptr_iff.mp h), rfl⟩

theorem checkWorld_ok (h : checkWorld r ge A lits = true) (pos : 0 < r.lo) (small : r.mid < 2 ^ 64) (hi : r.image = imageOf ge A lits stub) :
    World A (textZones r.lo r.mid) r.image r.entry ge r.start.mem := by
  simp only [checkWorld, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨fns, exts⟩, consts⟩, devices⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro id b a hb ha
    rw [hi] at ha
    simpa [imageOf, hb] using ha
  · intro b f hf
    obtain ⟨base, hb, hc⟩ := (Option.any_eq_true _ _).mp (fns _ (mem_functions hf))
    exact ⟨base, hb, checkFunction_ok hc pos small⟩
  · intro b ef hf
    obtain ⟨a, ha, hc⟩ := (Option.any_eq_true _ _).mp (exts _ (mem_externals hf))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨a, ha, hc.1.2, checkStub_ok hc.2 pos small⟩
  · intro dbl bits a ha
    rw [hi] at ha
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
    have key : x.1 = (dbl, bits) := by simpa using List.find?_some hx
    have := consts _ (List.mem_of_find?_eq_some hx)
    obtain ⟨⟨d, v⟩, a⟩ := x
    cases key
    simp only [checkConstant, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := this
    have text : ∀ k, k < (if dbl then 8 else 4) → Reserved r.lo r.mid (a + BitVec.ofNat 64 k) := by
      intro k hk
      rw [Reserved, add_toNat h₃ hk small]
      omega
    exact ⟨h₁, fun k hk => ⟨textZones_fixed.mpr (text k hk), text k hk⟩⟩
  · intro b f hf used b'
    rcases Bool.or_eq_true _ _ |>.mp devices with h | h
    · have := List.all_eq_true.mp h _ (mem_functions hf)
      simp only [used, Bool.not_true, Bool.false_eq_true] at this
    · unfold LCC.Genv.block_is_volatile
      split
      · rename_i gv hv
        have := List.all_eq_true.mp h _ (PTree.elements_correct _ _ _ (LCC.Genv.find_var_info_iff.mp hv))
        simpa using this
      · rfl

/-- Library functions lie between `lo` and `mid`. -/
theorem checkWorld_entries (h : checkWorld r ge A lits = true)
    (he : r.entries = (externals ge).filterMap fun (b, ef) => (A b).map (·, ef)) {a : Address} (out : ¬ Reserved r.lo r.mid a) :
    r.entry a = none := by
  simp only [checkWorld, Bool.and_eq_true, List.all_eq_true] at h
  unfold Loading.entry
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro x hx eq
  rw [he] at hx
  obtain ⟨⟨b, ef⟩, hb, hx⟩ := List.mem_filterMap.mp hx
  obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨a'', ha', hc⟩ := (Option.any_eq_true _ _).mp (h.1.1.2 _ hb)
  cases ha.symm.trans ha'
  simp only [checkStub, Bool.and_eq_true, decide_eq_true_eq] at hc
  cases eq_of_beq eq
  exact out ⟨hc.2.1.1.2, hc.1.1⟩

/-! ## The address of the stack -/

theorem World.move {A' : Place} {zones : Zones} {img : Image} {library : Address → Option ExternalFunction} {mem : Memory}
    (h : World A zones img library ge mem) (same : ∀ b a, Pos.lt b ge.genv_next → A b = some a → A' b = some a) :
    World A' zones img library ge mem := by
  refine ⟨fun id b a hs ha => same _ _ (ge.genv_symb_range hs) (h.symbol id b a hs ha), fun b f hf => ?_, fun b ef hf => ?_,
    h.literal, h.devices⟩
  · obtain ⟨base, hb, hp⟩ := h.internal b f hf
    exact ⟨base, same _ _ (ge.genv_defs_range (LCC.Genv.find_funct_ptr_iff.mp hf)) hb, hp⟩
  · obtain ⟨a, ha, ho⟩ := h.external b ef hf
    exact ⟨a, same _ _ (ge.genv_defs_range (LCC.Genv.find_funct_ptr_iff.mp hf)) ha, ho⟩

theorem storeItems_congr {A' : Place} (same : ∀ id b, LCC.Genv.find_symbol ge id = some b → A b = A' b) (l : List InitData)
    (t : Table) (a : Address) : storeItems A ge t a l = storeItems A' ge t a l := by
  induction l generalizing t a with
  | nil => rfl
  | cons d l ih =>
    have e : storeItem A ge t a d = storeItem A' ge t a d := by
      cases d <;> try rfl
      rename_i id ofs
      simp only [storeItem]
      cases h : LCC.Genv.find_symbol ge id with
      | none => rfl
      | some b => simp only [Option.bind_some, same id b h]
    simp only [storeItems, e, ih]

theorem storeData_congr {A' : Place} (same : ∀ id b, LCC.Genv.find_symbol ge id = some b → A b = A' b) (l : List Def)
    (t : Table) (c : Cursor) : storeData A ge t c l = storeData A' ge t c l := by
  induction l generalizing t c with
  | nil => rfl
  | cons d l ih =>
    obtain ⟨id, f | v⟩ := d
    · simp only [storeData, ih]
    · simp only [storeData, storeItems_congr same, ih]

/-- States in which the loaded program may start: control at `main`, an address
    outside the program to return to, an aligned stack with room for `size` bytes above the
    program, and code, constants and variables in memory. Everything else may
    be different from `r.start`. -/
structure Launch [Caller] (r : Loading) (size : Nat) (s : MState) : Prop where
  pc : s.pc = r.start.pc
  link : s.x 30 = Caller.address
  outside : ¬ Reserved r.lo r.mid (s.x 30)
  aligned : s.sp.toNat % 16 = 0
  room : r.limit + size ≤ s.sp.toNat
  code : ∀ x : Address, r.lo ≤ x.toNat → x.toNat < r.mid → s.mem x = r.start.mem x
  data : ∀ x : Address, r.data ≤ x.toNat → x.toNat < r.limit → s.mem x = r.start.mem x

theorem build_launch [Caller] (h : build p align lo mid data size lits stub t₀ = some r) (hl : lib.entry = r.entry) {s : MState} (launch : Launch r size s) :
    Loaded (r.zones size s.sp) r.image lib size p s := by
  obtain ⟨main, hmain, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · rename_i ok
    obtain ⟨pos, le, le', code, room, al, al', world⟩ := ok
    generalize hr : Loading.mk _ _ _ _ _ _ _ = r' at h world
    cases h
    subst hr
    generalize hc : plan p align lo data = c at *
    have dle : data ≤ c.data := by rw [← hc]; exact (Cursor.addAll_le p.prog_defs (.start align lo data)).2.1
    have top : c.data ≤ c.top := alignUp_le _ _
    obtain ⟨pc, link, outside, aligned, above, codes, values⟩ := launch
    dsimp only at pc outside above codes values
    have high := s.sp.isLt
    refine ⟨by rw [pc]; exact hmain, link, ⟨outside, by rw [hl]; exact checkWorld_entries world rfl outside⟩, ⟨aligned, by omega⟩, ?_⟩
    · intro m₀ m stk init alloc
      have place : ∀ q b a, Pos.lt b c.next → PTree.get b c.places = some a → placeAt c q b = some a := by
        intro q b a lt h
        rw [placeAt, if_neg (by rintro rfl; exact Pos.lt_irrefl _ lt), h]
      have done : ∀ q, storeData (placeAt c q) (LCC.Genv.globalenv p) t₀ (.start align lo data) p.prog_defs = some t →
          Below (placeAt c q) lo data m₀ c.code c.data ∧ MemRel (placeAt c q) m₀ (look t) ∧ c.next = m₀.nextblock := by
        intro q ht
        have done := storeData_ok (lo := lo) (mid := data) (A := placeAt c q) (c := .start align lo data) pos (by omega) (by omega) init ht rfl
          ⟨fun _ _ h => absurd h (Mem.perm_empty _ _ _ _), fun _ _ _ _ _ _ _ h => absurd h (Mem.perm_empty _ _ _ _)⟩
          (fun _ _ _ _ _ h => absurd h (Mem.perm_empty _ _ _ _))
          (by rw [show Cursor.addAll _ p.prog_defs = c from hc]; exact place q) (Nat.le_refl _) (Nat.le_refl _)
          (by rw [show Cursor.addAll _ p.prog_defs = c from hc]; omega)
          (by rw [show Cursor.addAll _ p.prog_defs = c from hc]; omega)
        rwa [show Cursor.addAll _ p.prog_defs = c from hc] at done
      have next : c.next = (LCC.Genv.globalenv p).genv_next :=
        (done _ ht).2.2.trans (LCC.Genv.init_mem_genv_next p init).symm
      have qn : (s.sp - POfs.repr (size : Int)).toNat = s.sp.toNat - size := by
        rw [show POfs.repr (size : Int) = BitVec.ofNat 64 size from ofInt_natCast size, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      obtain ⟨q, hq⟩ : ∃ q, q = s.sp - POfs.repr (size : Int) := ⟨_, rfl⟩
      rw [← hq] at qn
      have same : ∀ id b, LCC.Genv.find_symbol (LCC.Genv.globalenv p) id = some b → placeOf c b = placeAt c q b := by
        intro id b hs
        have lt : Pos.lt b c.next := next ▸ (LCC.Genv.globalenv p).genv_symb_range hs
        have ne : b ≠ c.next := by rintro rfl; exact Pos.lt_irrefl _ lt
        rw [placeOf, placeAt, placeAt, if_neg ne, if_neg ne]
      rw [storeData_congr same] at ht
      obtain ⟨below, rel, next'⟩ := done q ht
      have hs : stk = c.next := (Mem.alloc_result _ _ _ _ _ alloc).trans next'.symm
      have stack : placeAt c q stk = some q := by rw [placeAt, if_pos hs]
      have rel : MemRel (placeAt c q) m₀ s.mem := by
        intro b o a from_ ha hp
        have value := rel b o a from_ ha hp
        obtain ⟨a', ha', h⟩ := below.inside b o (Mem.perm_implies _ _ _ _ _ _ hp (by constructor))
        cases ha.symm.trans ha'
        have e : (a + BitVec.ofInt 64 o).toNat = a.toNat + o.toNat := by
          rw [BitVec.toNat_add, BitVec.toNat_ofInt]; omega
        rcases h with ⟨rfl, h₁, h₂, -⟩ | ⟨h₁, h₂, h₃⟩
        · rw [codes _ (by omega) (by omega)]; exact value
        · rw [values _ (by omega) (by omega)]; exact value
      refine ⟨placeAt c q, stack.trans (congrArg some hq), ?_, rel.alloc alloc, ?_, ?_⟩
      · rw [hl]
        refine (((checkWorld_ok world pos (show mid < 2 ^ 64 by omega) rfl).congr fun x hx => ?_).rights ?_ (fun _ => Loading.text)
          fun _ h => h).move fun b a lt h => ?_
        · obtain ⟨h₁, h₂⟩ := textZones_fixed.mp hx
          exact codes x h₁ h₂
        · intro x hx w
          obtain ⟨h₁, h₂⟩ := textZones_fixed.mp hx
          dsimp only [Loading.zones] at h₁ h₂ w
          omega
        have ne : b ≠ c.next := by rintro rfl; exact Pos.lt_irrefl _ (next ▸ lt)
        rw [placeOf, placeAt, if_neg ne] at h
        rw [placeAt, if_neg ne, h]
      · refine (below.alloc (data' := q.toNat + size) (by omega) dle alloc stack (by omega) (by omega)).layout pos (by omega)
          (by omega) (by omega) (by omega) (fun x h₁ h₂ => .inl ⟨h₁, Nat.lt_of_lt_of_le h₂ code⟩) fun b o a hp ha => ?_
        refine (Or.imp_right (fun h => ⟨Or.inr h, h⟩) : _ ∨ _ → _ ∨ _ ∧ (data ≤ (a + BitVec.ofInt 64 o).toNat ∧ (a + BitVec.ofInt 64 o).toNat < c.top ∨
          s.sp.toNat ≤ (a + BitVec.ofInt 64 o).toNat + size ∧ (a + BitVec.ofInt 64 o).toNat < s.sp.toNat)) ?_
        have inv := Mem.perm_alloc_inv _ _ _ _ _ alloc b o _ _ hp
        split at inv
        · subst b
          cases stack.symm.trans ha
          have : (q + BitVec.ofInt 64 o).toNat = q.toNat + o.toNat := by
            rw [BitVec.toNat_add, BitVec.toNat_ofInt]; omega
          exact .inr (.inr (by omega))
        · exact (below.address (by omega) inv ha).imp_right fun h => .inl (h.imp_right (Nat.lt_of_lt_of_le · top))
      · intro b a ha
        have lt : Pos.lt b c.next.succ := by
          refine Classical.byContradiction fun no => ?_
          have le : Pos.le c.next.succ b := Nat.le_of_not_lt no
          have ne : b ≠ c.next := by rintro rfl; exact Pos.lt_irrefl _ (Nat.lt_of_lt_of_le (Pos.lt_succ _) le)
          have old : Pos.le ((Cursor.start align lo data).addAll p.prog_defs).next b := by
            rw [show Cursor.addAll _ p.prog_defs = c from hc]
            exact Pos.le_trans (Pos.le_succ _) le
          have none := Cursor.addAll_new p.prog_defs (.start align lo data) old
          rw [show Cursor.addAll _ p.prog_defs = c from hc] at none
          rw [placeAt, if_neg ne, none] at ha
          cases (PTree.gempty _ b).symm.trans ha
        rw [Mem.valid_block, Mem.nextblock_alloc _ _ _ _ _ alloc, ← next']
        exact lt
  · contradiction

theorem load_launch [Caller] (h : load p align lo size stub = some r) (hl : lib.entry = r.entry) {s : MState} (launch : Launch r size s) :
    Loaded (r.zones size s.sp) r.image lib size p s := by
  obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.mp h
  exact build_launch h hl launch

theorem load_start (h : load p align lo size stub = some r) : Launch r size r.start := by
  obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨main, hmain, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · rename_i ok
    cases h
    have e : ∀ n : Nat, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun n h => by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h
    refine ⟨rfl, rfl, fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le ok.1 h.1), ?_, Nat.le_of_eq (e _ ok.2.2.2.2.1).symm, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    dsimp only
    rw [e _ ok.2.2.2.2.1]
    omega
  · contradiction

theorem load_loaded (h : load p align lo size stub = some r) (hl : lib.entry = r.entry) :
    Loaded (r.zones size r.start.sp) r.image lib size p r.start := load_launch h hl (load_start h)

/-- The same program with another stack. -/
def Loading.resize (r : Loading) (size : Nat) : Loading :=
  { r with start := { r.start with sp := BitVec.ofNat 64 (r.limit + size) } }

/-- The size of the stack has no effect on code and data. -/
theorem load_resize {size' : Nat} (h : load p align lo size stub = some r) (al : size' % 16 = 0) (room : r.limit + size' < 2 ^ 64) :
    load p align lo size' stub = some (r.resize size') := by
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨main, hmain, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t', ht', h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · rename_i ok
    cases h
    obtain ⟨h₁, h₂, h₃, h₄, -, h₅, -, world⟩ := ok
    refine Option.bind_eq_some_iff.mpr ⟨t, ht, Option.bind_eq_some_iff.mpr ⟨main, hmain, Option.bind_eq_some_iff.mpr ⟨t', ht', ?_⟩⟩⟩
    dsimp only
    rw [if_pos ⟨h₁, h₂, h₃, h₄, room, h₅, al, world⟩]
    rfl
  · contradiction

theorem load_stub (h : load p align lo size stub = some r) : r.image.stub = stub := by
  obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨main, hmain, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · cases h; rfl
  · contradiction

/-- The program does not contain builtins that CompCert treats as unknown. -/
def plainBuiltins (p : Asm.Program) : Bool :=
  (functions (LCC.Genv.globalenv p)).all fun (_, f) => f.fn_code.all fun
    | .Pbuiltin (.EF_builtin name sg) _ _ => (ExtraBuiltin.lookup name sg).isNone
    | _ => true

theorem plainBuiltins_ok [ExternalCalls] (h : plainBuiltins p = true) : KnowsExtra p := by
  intro b f name sg args res x hf hi hx
  have := List.all_eq_true.mp (List.all_eq_true.mp h _ (mem_functions hf)) _ hi
  simp only [hx, Option.isNone_some, Bool.false_eq_true] at this

/-- A library without functions, for programs that declare none. -/
def closed (r : Loading) : Library := ⟨r.entry, fun _ _ _ _ => False⟩

theorem closed_faithful [Caller] [ExternalCalls] (abi : Archi.AbiKind) (zones : Zones) (img : Image) (size : Int)
    (h : externals (LCC.Genv.globalenv p) = []) (extra : KnowsExtra p) : Faithful abi zones img (closed r) size p := by
  refine ⟨?_, fun h => h.elim, fun h => h.elim, extra⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf
  have := mem_externals hf
  rw [h] at this
  contradiction

end LCC.AArch64.Machine
