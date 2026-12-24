/-
  A linker and loader for expanded programs. This follows
  `LCC/AArch64/Machine/Loader.lean`.

  `load` gives every definition an address, lowers the code to machine words,
  writes code and data into memory and returns the state in which `main`
  starts. Functions of CompCert's runtime library get their code from
  `Stubs.lean`. The proof has two parts: data correspond to `Genv.init_mem` by
  construction (`Data.lean`), and that the words of the code are where they
  belong is read back from the finished memory.

  The stack may also be elsewhere, for example where an operating system puts
  it: `Launch` describes all states in which the loaded program may start.
-/
import LCC.ARM.Machine.Data
import LCC.ARM.Machine.Runtime

namespace LCC.ARM.A32
open Asm

attribute [local instance] byteOffsets

/-! ## Addresses -/

def plan (p : Asm.Program) (lo data : Nat) : Cursor := Cursor.addAll ⟨PTree.empty _, .xH, lo, data⟩ p.prog_defs

/-- The stack block is allocated after all definitions. Its address is `q`. -/
def placeAt (c : Cursor) (q : Address) : Place := fun b => if b = c.next then some q else PTree.get b c.places

/-- By default the stack is behind the data. -/
def placeOf (c : Cursor) : Place := placeAt c (BitVec.ofNat 32 c.data)

def addresses (ge : Genv Asm.Fundef) (A : Place) : Ident → Option Address := fun id => (ge.symbols id).bind A

def functions (ge : Genv Asm.Fundef) : List (Block × Function) :=
  (PTree.elements ge.defs).filterMap fun
    | (b, .Gfun (.Internal f)) => some (b, f)
    | _ => none

def externals (ge : Genv Asm.Fundef) : List (Block × ExternalFunction) :=
  (PTree.elements ge.defs).filterMap fun
    | (b, .Gfun (.External ef)) => some (b, ef)
    | _ => none

structure Loading where
  address : Ident → Option Address
  /-- Addresses of the library functions. -/
  entries : List (Address × ExternalFunction)
  /-- Code lies from `lo` to `mid`, variables from `data` to `limit`. -/
  lo : Nat
  mid : Nat
  data : Nat
  limit : Nat
  start : MState

def Loading.entry (r : Loading) (a : Address) : Option ExternalFunction := (r.entries.find? (·.1 == a)).map (·.2)

/-! ## Checks on the finished memory -/

def holdsCode (mem : Memory) : Address → List Item → Bool
  | _, [] => true
  | pc, x :: l => BitVec.ofNat 32 (readBytes mem pc 4) == x.word && holdsCode mem (pc + 4) l

def checkFunction [Caller] (r : Loading) (f : Function) (base : Address) : Bool :=
  let size := 4 * codeWords f.fn_code
  base.toNat % 4 == 0 && small f.fn_code && decide (r.lo ≤ base.toNat) && decide (base.toNat + size ≤ r.mid) &&
    (match lowerFunction r.address base f with
      | some out => holdsCode r.start.mem base out
      | none => false) &&
    (Caller.address :: r.entries.map (·.1)).all fun a => !(decide (base.toNat ≤ a.toNat) && decide (a.toNat < base.toNat + size))

def checkWorld [Caller] (r : Loading) (ge : Genv Asm.Fundef) (A : Place) : Bool :=
  (functions ge).all (fun (b, f) => (A b).any (checkFunction r f)) &&
  (externals ge).all (fun (b, ef) => (A b).any fun a => decide (r.entry a = some ef) && a != Caller.address)

/-- The code of a library function, if it has code, is at its address. -/
def checkStub [Caller] (soft : Bool) (r : Loading) (x : Address × ExternalFunction) : Bool :=
  match stub soft x.2 with
  | none => true
  | some st => x.1.toNat % 4 == 0 && holdsCode r.start.mem x.1 st.code && decide (r.lo ≤ x.1.toNat) &&
    decide (x.1.toNat + 4 * st.code.length ≤ r.mid) &&
    !(decide (x.1.toNat ≤ (Caller.address).toNat) && decide ((Caller.address).toNat < x.1.toNat + 4 * st.code.length))

/-- The volatile accesses of the code are ordinary loads and stores: the
    code has no builtin, or no global variable is volatile. -/
def quiet (ge : Genv Asm.Fundef) : Bool :=
  (functions ge).all (fun x => x.2.fn_code.all fun i => !isBuiltin i) || calm ge

/-! ## Loading -/

/-- The program with its code already in `t₀`. `soft` selects the calling
    convention without floating-point registers. -/
def build [Caller] (soft : Bool) (p : Asm.Program) (lo mid data size : Nat) (t₀ : Table) : Option Loading :=
  let ge := Genv.globalenv p
  let c := plan p lo data
  let A := placeOf c
  let address := addresses ge A
  (address p.prog_main).bind fun main =>
  (storeData A ge.symbols t₀ ⟨PTree.empty _, .xH, lo, data⟩ p.prog_defs).bind fun t =>
    let r : Loading :=
      { address, entries := (externals ge).filterMap fun (b, ef) => (A b).map (·, ef), lo, mid, data, limit := c.data
        start := { x := upd (upd (fun _ => 0) 14 Caller.address) 13 (BitVec.ofNat 32 (c.data + size)), pc := main, d := fun _ => 0
                   flags := ⟨false, false, false, false⟩, fflags := ⟨false, false, false, false⟩, mem := look t } }
    if 0 < lo ∧ lo % 16 = 0 ∧ lo ≤ mid ∧ mid ≤ data ∧ data % 16 = 0 ∧ c.code ≤ mid ∧ c.data + size < 2 ^ 32 ∧ size % 8 = 0 ∧
        checkWorld r ge A = true ∧ r.entries.all (checkStub soft r) = true ∧ quiet ge = true then some r
    else none

def storeCode (t : Table) (pc : Address) : List Item → Table
  | [] => t
  | x :: l => storeCode (put t pc 4 (x.word.setWidth 64)) (pc + 4) l

def storeStub (soft : Bool) (A : Place) (t : Table) (x : Block × ExternalFunction) : Table :=
  match A x.1, stub soft x.2 with
  | some a, some st => storeCode t a st.code
  | _, _ => t

/-- Space between code and variables: a page of 64 KiB, so that they can have
    different permissions. -/
def gap : Nat := 0x10000

/-- Load `p` from address `lo` on, with `size` bytes of stack. -/
def load [Caller] (soft : Bool) (p : Asm.Program) (lo size : Nat) : Option Loading :=
  let ge := Genv.globalenv p
  let mid := after (plan p lo 0).code 0
  let A := placeOf (plan p lo (mid + gap))
  ((functions ge).foldlM (fun t (b, f) => (A b).bind fun base =>
      (lowerFunction (addresses ge A) base f).map (storeCode t base)) (∅ : Table)).bind fun t =>
    build soft p lo mid (mid + gap) size ((externals ge).foldl (storeStub soft A) t)

/-! ## Correctness -/

variable [Caller] {soft : Bool} {cfg : Config} {p : Asm.Program} {lo mid data size : Nat} {t₀ : Table} {r : Loading} {ge : Genv Asm.Fundef} {A : Place}
  {lib : Library} {Z : Zones} {f : Function} {base : Address} {b : Block}

theorem holdsCode_ok {mem : Memory} {l : List Item} {pc : Address} (h : holdsCode mem pc l = true) : Holds mem pc l := by
  induction l generalizing pc with
  | nil => intro k x hx; simp at hx
  | cons y l ih =>
    simp only [holdsCode, Bool.and_eq_true, beq_iff_eq] at h
    intro k x hx
    cases k with
    | zero => cases hx; simpa using h.1
    | succ k =>
      have := ih h.2 k x (by simpa using hx)
      rwa [show pc + 4 + BitVec.ofNat 32 (4 * k) = pc + BitVec.ofNat 32 (4 * (k + 1)) by
        rw [BitVec.add_assoc, show 4 * (k + 1) = 4 + 4 * k by omega, BitVec.ofNat_add]; rfl] at this

theorem add_toNat {a : Address} {k size mid : Nat} (h : a.toNat + size ≤ mid) (lt : k < size) (small : mid < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem checkFunction_ok (h : checkFunction r f base = true) (pos : 0 < r.lo) (small : r.mid < 2 ^ 32) :
    Placed (Reserved r.lo r.mid) r.address r.entry r.start.mem f base := by
  simp only [checkFunction, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨al, check⟩, lower⟩, upper⟩, code⟩, own⟩ := h
  refine ⟨al, check, ?_, fun k hk => ?_, fun k hk => ⟨?_, fun e => ?_⟩⟩
  · split at code
    · exact ⟨_, by assumption, holdsCode_ok code⟩
    · contradiction
  · rw [Reserved, add_toNat upper hk small]
    omega
  · have e := add_toNat upper hk small
    unfold Loading.entry
    rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro x hx eq
    have := List.all_eq_true.mp own x.1 (List.mem_cons_of_mem _ (List.mem_map_of_mem hx))
    rw [eq_of_beq eq, e] at this
    simp at this
    omega
  · have at_ := add_toNat upper hk small
    have := List.all_eq_true.mp own _ List.mem_cons_self
    rw [← e, at_] at this
    simp at this
    omega

theorem mem_functions (h : ge.find_funct_ptr b = some (.Internal f)) : (b, f) ∈ functions ge :=
  List.mem_filterMap.mpr ⟨_, PTree.elements_correct _ _ _ (Genv.funct_ptr_def h), rfl⟩

theorem mem_externals {ef : ExternalFunction} (h : ge.find_funct_ptr b = some (.External ef)) : (b, ef) ∈ externals ge :=
  List.mem_filterMap.mpr ⟨_, PTree.elements_correct _ _ _ (Genv.funct_ptr_def h), rfl⟩

theorem checkWorld_ok (h : checkWorld r ge A = true) (pos : 0 < r.lo) (small : r.mid < 2 ^ 32) (hi : r.address = addresses ge A) :
    World A (Reserved r.lo r.mid) r.address r.entry ge r.start.mem := by
  simp only [checkWorld, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨fns, exts⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro id b a hb ha
    change r.address id = some a at ha
    rw [hi] at ha
    simpa [addresses, hb] using ha
  · intro b f hf
    obtain ⟨base, hb, hc⟩ := (Option.any_eq_true _ _).mp (fns _ (mem_functions hf))
    exact ⟨base, hb, checkFunction_ok hc pos small⟩
  · intro b ef hf
    obtain ⟨a, ha, hc⟩ := (Option.any_eq_true _ _).mp (exts _ (mem_externals hf))
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
    exact ⟨a, ha, hc.1, hc.2⟩

/-! ## The address of the stack -/

theorem globals_below (p : Asm.Program) : Genv.WF (fun _ => True) (Genv.globalenv p) :=
  Genv.globalenv_wf p _ fun _ _ => trivial

theorem World.move {A' : Place} {fixed : Address → Prop} {address : Ident → Option Address} {library : Address → Option ExternalFunction}
    {mem : Memory} (h : World A fixed address library (Genv.globalenv p) mem)
    (same : ∀ b a, Pos.lt b (Genv.globalenv p).next → A b = some a → A' b = some a) :
    World A' fixed address library (Genv.globalenv p) mem := by
  have wf := globals_below p
  refine ⟨fun id b a hs ha => same _ _ (wf.symbols _ _ hs) (h.symbol id b a hs ha), fun b f hf => ?_, fun b ef hf => ?_⟩
  · obtain ⟨base, hb, hp⟩ := h.internal b f hf
    exact ⟨base, same _ _ (wf.defs _ _ (Genv.funct_ptr_def hf)).1 hb, hp⟩
  · obtain ⟨a, ha, ho⟩ := h.external b ef hf
    exact ⟨a, same _ _ (wf.defs _ _ (Genv.funct_ptr_def hf)).1 ha, ho⟩

omit [Caller] in
theorem storeItems_congr {A' : Place} {syms : Symbols} (same : ∀ id b, syms id = some b → A b = A' b) (l : List InitData)
    (t : Table) (a : Address) : storeItems A syms t a l = storeItems A' syms t a l := by
  induction l generalizing t a with
  | nil => rfl
  | cons d l ih =>
    have e : storeItem A syms t a d = storeItem A' syms t a d := by
      cases d <;> try rfl
      rename_i id ofs
      simp only [storeItem]
      cases h : syms id with
      | none => rfl
      | some b => simp only [Option.bind_some, same id b h]
    simp only [storeItems, e, ih]

omit [Caller] in
theorem storeData_congr {A' : Place} {syms : Symbols} (same : ∀ id b, syms id = some b → A b = A' b) (l : List Def)
    (t : Table) (c : Cursor) : storeData A syms t c l = storeData A' syms t c l := by
  induction l generalizing t c with
  | nil => rfl
  | cons d l ih =>
    obtain ⟨id, f | v⟩ := d
    · simp only [storeData, ih]
    · simp only [storeData, storeItems_congr same, ih]

/-- With these rights the program can run: its code may be executed and cannot
    change, its variables and `size` bytes below `sp` can be read and changed. -/
structure Suffices (Z : Zones) (r : Loading) (size : Nat) (sp : Address) : Prop where
  text : ∀ x : Address, r.lo ≤ x.toNat → x.toNat < r.mid → Z.text x
  data : ∀ x : Address, r.data ≤ x.toNat → x.toNat < r.limit → ¬ Z.fixed x ∧ Z.readable x
  stack : ∀ x : Address, sp.toNat ≤ x.toNat + size → x.toNat < sp.toNat → ¬ Z.fixed x ∧ Z.readable x

/-- The least rights that suffice. -/
def Loading.zones (r : Loading) (size : Nat) (sp : Address) : Zones where
  fixed x := ¬ (r.data ≤ x.toNat ∧ x.toNat < r.limit) ∧ ¬ (sp.toNat ≤ x.toNat + size ∧ x.toNat < sp.toNat)
  code x := r.lo ≤ x.toNat ∧ x.toNat < r.mid
  readable x := (r.lo ≤ x.toNat ∧ x.toNat < r.mid) ∨ (r.data ≤ x.toNat ∧ x.toNat < r.limit) ∨
    (sp.toNat ≤ x.toNat + size ∧ x.toNat < sp.toNat)

/-- States in which the loaded program may start: control at `main`, the
    address to return to, an aligned stack with room for `size` bytes above
    the program, and code and variables in memory. Everything else may be
    different from `r.start`. -/
structure Launch [Caller] (Z : Zones) (r : Loading) (size : Nat) (s : MState) : Prop where
  pc : s.pc = r.start.pc
  link : s.x 14 = Caller.address
  aligned : (s.x 13).toNat % 8 = 0
  room : r.limit + size ≤ (s.x 13).toNat
  code : ∀ x : Address, r.lo ≤ x.toNat → x.toNat < r.mid → s.mem x = r.start.mem x
  data : ∀ x : Address, r.data ≤ x.toNat → x.toNat < r.limit → s.mem x = r.start.mem x
  rights : Suffices Z r size (s.x 13)

omit [Caller] in
theorem addAll_aligned (l : List Def) (c : Cursor) (code : c.code % 4 = 0) (data : c.data % 4 = 0)
    (h : ∀ b a, PTree.get b c.places = some a → a.toNat % 4 = 0) :
    ∀ b a, PTree.get b (c.addAll l).places = some a → a.toNat % 4 = 0 := by
  induction l generalizing c with
  | nil => exact h
  | cons d l ih =>
    refine ih (c.add d) ?_ ?_ ?_
    · obtain ⟨_, _ | _⟩ := d <;> simp only [Cursor.add, after] <;> omega
    · obtain ⟨_, _ | _⟩ := d <;> simp only [Cursor.add, after] <;> omega
    · intro b a
      obtain ⟨_, _ | _⟩ := d <;> simp only [Cursor.add, PTree.gsspec] <;> split
      · rintro ⟨⟩; rw [BitVec.toNat_ofNat]; omega
      · exact h b a
      · rintro ⟨⟩; rw [BitVec.toNat_ofNat]; omega
      · exact h b a

omit [Caller] in
theorem addAll_mod (l : List Def) (c : Cursor) (data : c.data % 16 = 0) : (c.addAll l).data % 16 = 0 := by
  induction l generalizing c with
  | nil => exact data
  | cons d l ih =>
    refine ih (c.add d) ?_
    obtain ⟨_, _ | _⟩ := d <;> simp only [Cursor.add, after] <;> omega

theorem build_launch (little : cfg.big_endian = false) (h : build soft p lo mid data size t₀ = some r) (hl : lib.entry = r.entry) {s : MState}
    (launch : Launch Z r size s) : Loaded cfg size p Z r.address lib s := by
  obtain ⟨main, hmain, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · rename_i ok
    obtain ⟨pos, loal, le, le', dal, code, room, al, world, -, quiet⟩ := ok
    generalize hr : Loading.mk _ _ _ _ _ _ _ = r' at h world
    cases h
    subst hr
    generalize hc : plan p lo data = c at *
    have dle : data ≤ c.data := by rw [← hc]; exact (Cursor.addAll_le p.prog_defs ⟨PTree.empty _, .xH, lo, data⟩).2.1
    obtain ⟨pc, link, aligned, above, codes, values, text, writes, frames⟩ := launch
    dsimp only at pc above codes values text writes
    have high := (s.x 13).isLt
    refine ⟨by rw [pc]; exact hmain, link, ?_, fun b f i func mem builtin => ?_⟩
    rotate_left
    · rcases Bool.or_eq_true _ _ ▸ quiet with none | calm
      · have := List.all_eq_true.mp (List.all_eq_true.mp none _ (mem_functions func)) i mem
        rw [builtin] at this
        cases this
      · exact calm_ok calm
    intro m₀ m stk init alloc
    have place : ∀ q b a, Pos.lt b c.next → PTree.get b c.places = some a → placeAt c q b = some a := by
      intro q b a lt h
      rw [placeAt, if_neg (by rintro rfl; exact Pos.lt_irrefl _ lt), h]
    have alignedAt : ∀ q : Address, q.toNat % 4 = 0 → ∀ b a, placeAt c q b = some a → a.toNat % 4 = 0 := by
      intro q hq b a h
      unfold placeAt at h
      split at h
      · cases h; exact hq
      · rw [← hc] at h
        exact addAll_aligned p.prog_defs _ (by dsimp only; omega) (by dsimp only; omega) (by intro b a h; simp at h) b a h
    have done : ∀ q : Address, q.toNat % 4 = 0 →
        storeData (placeAt c q) (Genv.globalenv p).symbols t₀ ⟨PTree.empty _, .xH, lo, data⟩ p.prog_defs = some t →
        Below (placeAt c q) lo data m₀ c.code c.data ∧ MemRel (placeAt c q) m₀ (look t) ∧ c.next = m₀.nextblock := by
      intro q hq ht
      have done := storeData_ok (lo := lo) (mid := data) (A := placeAt c q) (c := ⟨PTree.empty _, .xH, lo, data⟩) little (alignedAt q hq) pos
        (by omega) (by omega) init ht rfl
        ⟨fun _ _ h => absurd h (Mem.perm_empty _ _ _ _), fun _ _ _ _ _ _ _ h => absurd h (Mem.perm_empty _ _ _ _)⟩
        (fun _ _ _ _ h => absurd h (Mem.perm_empty _ _ _ _))
        (by rw [show Cursor.addAll _ p.prog_defs = c from hc]; exact place q) (Nat.le_refl _) (Nat.le_refl _)
        (by rw [show Cursor.addAll _ p.prog_defs = c from hc]; omega)
        (by rw [show Cursor.addAll _ p.prog_defs = c from hc]; omega)
      rwa [show Cursor.addAll _ p.prog_defs = c from hc] at done
    have wf := globals_below p
    obtain ⟨q, hq⟩ : ∃ q, q = s.x 13 - I32.repr (size : Int) := ⟨_, rfl⟩
    have qn : q.toNat = (s.x 13).toNat - size := by
      rw [hq, show I32.repr (size : Int) = BitVec.ofNat 32 size from repr_natCast size, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have qal : q.toNat % 4 = 0 := by omega
    have next : c.next = (Genv.globalenv p).next := by
      have same : ∀ (l : List Def) (c : Cursor) (ge : Genv Asm.Fundef), c.next = ge.next →
          (c.addAll l).next = (l.foldl Genv.add_global ge).next := by
        intro l
        induction l with
        | nil => exact fun _ _ h => h
        | cons d l ih => exact fun c ge h => ih _ _ (by rw [Cursor.add_next, h]; rfl)
      rw [← hc]
      exact same p.prog_defs _ _ rfl
    have same : ∀ id b, (Genv.globalenv p).symbols id = some b → placeOf c b = placeAt c q b := by
      intro id b hs
      have lt : Pos.lt b c.next := next ▸ wf.symbols _ _ hs
      have ne : b ≠ c.next := by rintro rfl; exact Pos.lt_irrefl _ lt
      rw [placeOf, placeAt, placeAt, if_neg ne, if_neg ne]
    rw [storeData_congr same] at ht
    obtain ⟨below, rel, next'⟩ := done q qal ht
    have hs : stk = c.next := (Mem.alloc_result _ _ _ _ _ alloc).trans next'.symm
    have stack : placeAt c q stk = some q := by rw [placeAt, if_pos hs]
    have rel : MemRel (placeAt c q) m₀ s.mem := by
      intro b o a ha hp
      have value := rel b o a ha hp
      obtain ⟨a', ha', h⟩ := below.inside b o (Mem.perm_implies _ _ _ _ _ _ hp (by constructor))
      cases ha.symm.trans ha'
      have e : (a + BitVec.ofInt 32 o).toNat = a.toNat + o.toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_ofInt]; omega
      rcases h with ⟨rfl, h₁, h₂, -⟩ | ⟨h₁, h₂, h₃⟩
      · rw [codes _ (by omega) (by omega)]; exact value
      · rw [values _ (by omega) (by omega)]; exact value
    refine ⟨placeAt c q, stack.trans (congrArg some hq), ?_, rel.alloc alloc, ?_⟩
    · rw [hl]
      refine (((checkWorld_ok world pos (show mid < 2 ^ 32 by omega) rfl).congr fun x hx => codes x hx.1 hx.2).widen fun x hx => text x hx.1 hx.2).move fun b a lt h => ?_
      have ne : b ≠ c.next := by rintro rfl; exact Pos.lt_irrefl _ (next ▸ lt)
      rw [placeOf, placeAt, if_neg ne] at h
      rw [placeAt, if_neg ne, h]
    · refine (below.alloc (data' := q.toNat + size) (by omega) dle alloc stack (by omega) (by omega)).layout pos (by omega)
        (by omega) (by omega) (by omega) (alignedAt q qal) fun b o a hp ha => ?_
      have inv := Mem.perm_alloc_inv _ _ _ _ _ alloc b o _ _ hp
      split at inv
      · subst b
        cases stack.symm.trans ha
        have : (q + BitVec.ofInt 32 o).toNat = q.toNat + o.toNat := by
          rw [BitVec.toNat_add, BitVec.toNat_ofInt]; omega
        exact frames _ (by omega) (by omega)
      · have := below.address (by omega) inv ha
        exact writes _ this.1 this.2
  · contradiction

theorem load_launch (little : cfg.big_endian = false) (h : load soft p lo size = some r) (hl : lib.entry = r.entry) {s : MState}
    (launch : Launch Z r size s) : Loaded cfg size p Z r.address lib s := by
  obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.mp h
  exact build_launch little h hl launch

theorem load_start (h : load soft p lo size = some r) : Launch (r.zones size (r.start.x 13)) r size r.start := by
  obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨main, hmain, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · rename_i ok
    cases h
    obtain ⟨pos, loal, le, le', dal, code, room, al, world, -⟩ := ok
    have e : ∀ n : Nat, n < 2 ^ 32 → (BitVec.ofNat 32 n).toNat = n := fun n h => by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h
    have sp : (upd (upd (fun _ : Reg => (0 : BitVec 32)) 14 Caller.address) 13 (BitVec.ofNat 32 ((plan p lo (after (plan p lo 0).code 0 + gap)).data + size)) 13).toNat =
        (plan p lo (after (plan p lo 0).code 0 + gap)).data + size := by
      rw [upd, if_pos rfl, e _ room]
    refine ⟨rfl, rfl, ?_, Nat.le_of_eq sp.symm, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
    have := addAll_mod p.prog_defs ⟨PTree.empty _, .xH, lo, after (plan p lo 0).code 0 + gap⟩ dal
    change (plan p lo (after (plan p lo 0).code 0 + gap)).data % 16 = 0 at this
    · dsimp only
      rw [sp]
      omega
    · refine ⟨fun x h₁ h₂ => ⟨⟨h₁, h₂⟩, ⟨fun h => ?_, fun h => ?_⟩, .inl ⟨h₁, h₂⟩⟩, fun x h₁ h₂ => ⟨fun h => h.1 ⟨h₁, h₂⟩, .inr (.inl ⟨h₁, h₂⟩)⟩,
        fun x h₁ h₂ => ⟨fun h => h.2 ⟨h₁, h₂⟩, .inr (.inr ⟨h₁, h₂⟩)⟩⟩
      · have := h.1
        dsimp only at h₂ this
        omega
      · have := (Cursor.addAll_le p.prog_defs ⟨PTree.empty _, .xH, lo, after (plan p lo 0).code 0 + gap⟩).2.1
        change after (plan p lo 0).code 0 + gap ≤ (plan p lo (after (plan p lo 0).code 0 + gap)).data at this
        have := h.1
        dsimp only at h₂ this
        rw [sp] at this
        omega
  · contradiction

theorem load_loaded (little : cfg.big_endian = false) (h : load soft p lo size = some r) (hl : lib.entry = r.entry) :
    Loaded cfg size p (r.zones size (r.start.x 13)) r.address lib r.start := load_launch little h hl (load_start h)

/-! ## Library functions -/

/-- All functions that the program declares are in the library. -/
def complete (soft : Bool) (ge : Genv Asm.Fundef) : Prop := ∀ x ∈ externals ge, stub soft x.2 ≠ none

omit [Caller] in
theorem complete.known (h : complete soft ge) {ef : ExternalFunction} (hf : ge.find_funct_ptr b = some (.External ef)) : stub soft ef ≠ none :=
  h _ (mem_externals hf)

theorem load_entries (h : load soft p lo size = some r) : r.mid < 2 ^ 32 ∧ r.entries.all (checkStub soft r) = true ∧
    ∀ x ∈ r.entries, ∃ b, (b, x.2) ∈ externals (Genv.globalenv p) := by
  obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨main, hmain, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · rename_i ok
    cases h
    obtain ⟨-, -, -, -, -, -, room, -, -, stubs, -⟩ := ok
    refine ⟨?_, stubs, fun x hx => ?_⟩
    · have := (Cursor.addAll_le p.prog_defs ⟨PTree.empty _, .xH, lo, after (plan p lo 0).code 0 + gap⟩).2.1
      change after (plan p lo 0).code 0 + gap ≤ (plan p lo (after (plan p lo 0).code 0 + gap)).data at this
      dsimp only
      omega
    · obtain ⟨⟨b, ef⟩, hy, e⟩ := List.mem_filterMap.mp hx
      obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.mp e
      exact ⟨b, hy⟩
  · contradiction

theorem load_stocked (h : load soft p lo size = some r) (all : complete soft (Genv.globalenv p)) {s : MState} (launch : Launch Z r size s) :
    Stocked soft Z r.entry s.mem := by
  obtain ⟨small, stubs, from_⟩ := load_entries h
  intro a ef he
  obtain ⟨⟨a', ef'⟩, hx, e⟩ := Option.map_eq_some_iff.mp he
  cases e
  have at_ : a' = a := by simpa using List.find?_some hx
  subst at_
  have mem := List.mem_of_find?_eq_some hx
  obtain ⟨b, hb⟩ := from_ _ mem
  obtain ⟨st, hst⟩ := Option.ne_none_iff_exists'.mp (all _ hb)
  have check := List.all_eq_true.mp stubs _ mem
  simp only [checkStub, hst, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at check
  obtain ⟨⟨⟨⟨al, code⟩, lower⟩, upper⟩, out⟩ := check
  have inside : ∀ k < 4 * st.code.length, r.lo ≤ (a' + BitVec.ofNat 32 k).toNat ∧ (a' + BitVec.ofNat 32 k).toNat < r.mid := fun k hk => by
    rw [add_toNat upper hk small]; omega
  refine ⟨st, hst, al, fun k x hx => ?_, fun k hk => ⟨launch.rights.text _ (inside k hk).1 (inside k hk).2, fun e => ?_⟩⟩
  · have lt := (List.getElem?_eq_some_iff.mp hx).1
    rw [readBytes_congr (mem := r.start.mem) fun j hj => ?_]
    · exact holdsCode_ok code k x hx
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact launch.code _ (inside _ (by omega)).1 (inside _ (by omega)).2
  · have := add_toNat upper hk small
    rw [e] at this
    omega

end LCC.ARM.A32
