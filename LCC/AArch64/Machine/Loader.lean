/-
  A linker and loader for expanded programs.

  `load` gives every definition an address, lowers the code to machine words,
  writes code, constants and data into memory and returns the state in which
  `main` starts. The proof has two parts: data correspond to `Genv.init_mem`
  by construction (`Data.lean`), and that the words of the code are where
  they belong is read back from the finished memory.
-/
import LCC.AArch64.Machine.Data

namespace LCC.AArch64.Machine
open Asm

/-! ## Addresses -/

def plan (p : Asm.Program) (lo mid : Nat) : Cursor := Cursor.addAll ⟨PTree.empty _, .xH, lo, mid⟩ p.prog_defs

/-- The stack block is allocated after all definitions. -/
def placeOf (c : Cursor) : Place := fun b => if b = c.next then some (BitVec.ofNat 64 c.data) else PTree.get b c.places

/-- Constants with their addresses. -/
abbrev Constants := List ((Bool × BitVec 64) × Address)

def imageOf (ge : Genv) (A : Place) (lits : Constants) : Image where
  address id := (LCC.Genv.find_symbol ge id).bind A
  literal dbl bits := (lits.find? (·.1 == (dbl, bits))).map (·.2)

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
  /-- Code and constants lie from `lo` to `mid`. -/
  lo : Nat
  mid : Nat
  start : MState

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

def checkConstant (r : Loading) : (Bool × BitVec 64) × Address → Bool
  | ((dbl, bits), a) =>
    let size := if dbl then 8 else 4
    BitVec.ofNat 64 (readBytes r.start.mem a size) == bits && decide (r.lo ≤ a.toNat) && decide (a.toNat + size ≤ r.mid)

def checkWorld (r : Loading) (ge : Genv) (A : Place) (lits : Constants) : Bool :=
  (functions ge).all (fun (b, f) => (A b).any (checkFunction r f)) &&
  (externals ge).all (fun (b, ef) => (A b).any fun a => a != 0 && decide (r.entry a = some ef)) &&
  lits.all (checkConstant r)

/-! ## Loading -/

/-- The program with its code already in `t₀`. -/
def build (p : Asm.Program) (lo mid size : Nat) (lits : Constants) (t₀ : Table) : Option Loading :=
  let ge := LCC.Genv.globalenv p
  let c := plan p lo mid
  let A := placeOf c
  let img := imageOf ge A lits
  (img.address p.prog_main).bind fun main =>
  (storeData A ge t₀ ⟨PTree.empty _, .xH, lo, mid⟩ p.prog_defs).bind fun t =>
    let r : Loading :=
      { image := img, entries := (externals ge).filterMap fun (b, ef) => (A b).map (·, ef), lo, mid
        start := { x := fun _ => 0, sp := BitVec.ofNat 64 (c.data + size), pc := main, d := fun _ => 0
                   flags := ⟨false, false, false, false⟩, mem := look t } }
    if 0 < lo ∧ lo ≤ mid ∧ 0 < mid ∧ c.code ≤ mid ∧ c.data + size < 2 ^ 64 ∧ c.data % 16 = 0 ∧ size % 16 = 0 ∧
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

def storeCode (t : Table) (pc : Address) : List Inst → Table
  | [] => t
  | x :: l => storeCode (put t pc 4 (x.encode.setWidth 64)) (pc + 4) l

/-- Load `p` from address `lo` on, with `size` bytes of stack. -/
def load (p : Asm.Program) (lo size : Nat) : Option Loading :=
  let ge := LCC.Genv.globalenv p
  let fns := functions ge
  let codeEnd := (plan p lo 0).code
  let constants := (fns.flatMap fun (_, f) => f.fn_code.filterMap constantOf).eraseDups
  let lits : Constants := constants.zipIdx.map fun (x, k) => (x, BitVec.ofNat 64 (codeEnd + 8 * k))
  let mid := after codeEnd (8 * lits.length)
  let A := placeOf (plan p lo mid)
  let img := imageOf ge A lits
  let t₀ := lits.foldl (fun t ((dbl, bits), a) => put t a (if dbl then 8 else 4) bits) (∅ : Table)
  (fns.foldlM (fun t (b, f) => (A b).bind fun base =>
      (lowerCode (img.env f base) base f.fn_code).map (storeCode t base)) t₀).bind
    (build p lo mid size lits)

/-! ## Correctness -/

variable {p : Asm.Program} {lo mid size : Nat} {lits : Constants} {t₀ : Table} {r : Loading} {ge : Genv} {A : Place} {lib : Library}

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
    (small : r.mid < 2 ^ 64) : Placed (Reserved r.lo r.mid) r.image r.entry r.start.mem f base := by
  simp only [checkFunction, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨al, check⟩, lower⟩, upper⟩, code⟩, own⟩ := h
  refine ⟨al, check, ?_, ?_, ?_⟩
  · split at code
    · exact ⟨_, by assumption, holdsCode_ok code⟩
    · contradiction
  · intro k hk
    rw [Reserved, add_toNat upper hk small]
    omega
  · intro k hk
    have e := add_toNat upper hk small
    refine ⟨fun z => ?_, ?_⟩
    · rw [z] at e
      change 0 = _ at e
      omega
    · unfold Loading.entry
      rw [Option.map_eq_none_iff, List.find?_eq_none]
      intro x hx eq
      have := List.all_eq_true.mp own x hx
      rw [eq_of_beq eq, e] at this
      simp at this
      omega

theorem mem_functions {b : Block} {f : Function} (h : LCC.Genv.find_funct_ptr ge b = some (.Internal f)) : (b, f) ∈ functions ge :=
  List.mem_filterMap.mpr ⟨_, PTree.elements_correct _ _ _ (LCC.Genv.find_funct_ptr_iff.mp h), rfl⟩

theorem mem_externals {b : Block} {ef : ExternalFunction} (h : LCC.Genv.find_funct_ptr ge b = some (.External ef)) :
    (b, ef) ∈ externals ge :=
  List.mem_filterMap.mpr ⟨_, PTree.elements_correct _ _ _ (LCC.Genv.find_funct_ptr_iff.mp h), rfl⟩

theorem checkWorld_ok (h : checkWorld r ge A lits = true) (pos : 0 < r.lo) (small : r.mid < 2 ^ 64) (hi : r.image = imageOf ge A lits) :
    World A (Reserved r.lo r.mid) r.image r.entry ge r.start.mem := by
  simp only [checkWorld, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨fns, exts⟩, consts⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro id b a hb ha
    rw [hi] at ha
    simpa [imageOf, hb] using ha
  · intro b f hf
    obtain ⟨base, hb, hc⟩ := (Option.any_eq_true _ _).mp (fns _ (mem_functions hf))
    exact ⟨base, hb, checkFunction_ok hc pos small⟩
  · intro b ef hf
    obtain ⟨a, ha, hc⟩ := (Option.any_eq_true _ _).mp (exts _ (mem_externals hf))
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
    exact ⟨a, ha, hc⟩
  · intro dbl bits a ha
    rw [hi] at ha
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
    have key : x.1 = (dbl, bits) := by simpa using List.find?_some hx
    have := consts _ (List.mem_of_find?_eq_some hx)
    obtain ⟨⟨d, v⟩, a⟩ := x
    cases key
    simp only [checkConstant, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := this
    refine ⟨h₁, fun k hk => ?_⟩
    rw [Reserved, add_toNat h₃ hk small]
    omega

theorem build_loaded (h : build p lo mid size lits t₀ = some r) (hl : lib.entry = r.entry) :
    Loaded (Reserved r.lo r.mid) r.image lib size p r.start := by
  obtain ⟨main, hmain, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · rename_i ok
    obtain ⟨pos, le, pos', code, room, al, al', world⟩ := ok
    generalize hr : Loading.mk _ _ _ _ _ = r' at h world
    cases h
    subst hr
    generalize hc : plan p lo mid = c at *
    have spn : (BitVec.ofNat 64 (c.data + size)).toNat = c.data + size := by rw [BitVec.toNat_ofNat]; omega
    have dle : mid ≤ c.data := by rw [← hc]; exact (Cursor.addAll_le p.prog_defs ⟨PTree.empty _, .xH, lo, mid⟩).2.1
    refine ⟨hmain, rfl, ⟨?_, by omega⟩, ?_⟩
    · change (BitVec.ofNat 64 (c.data + size)).toNat % 16 = 0
      omega
    · intro m₀ m stk init alloc
      have place : ∀ b a, Pos.lt b c.next → PTree.get b c.places = some a → placeOf c b = some a := by
        intro b a lt h
        rw [placeOf, if_neg (by rintro rfl; exact Pos.lt_irrefl _ lt), h]
      have empty : Below (placeOf c) lo mid Mem.empty lo mid :=
        ⟨fun _ _ h => absurd h (Mem.perm_empty _ _ _ _), fun _ _ _ _ _ _ _ h => absurd h (Mem.perm_empty _ _ _ _)⟩
      have done := storeData_ok (A := placeOf c) (c := ⟨PTree.empty _, .xH, lo, mid⟩) pos pos' (by omega) init ht rfl empty
        (fun _ _ _ _ h => absurd h (Mem.perm_empty _ _ _ _))
        (by rw [show Cursor.addAll _ p.prog_defs = c from hc]; exact place) (Nat.le_refl _) (Nat.le_refl _)
        (by rw [show Cursor.addAll _ p.prog_defs = c from hc]; exact code)
        (by rw [show Cursor.addAll _ p.prog_defs = c from hc]; omega)
      rw [show Cursor.addAll _ p.prog_defs = c from hc] at done
      obtain ⟨below, rel, next⟩ := done
      have hs : stk = c.next := (Mem.alloc_result _ _ _ _ _ alloc).trans next.symm
      have stack : placeOf c stk = some (BitVec.ofNat 64 c.data) := by rw [placeOf, if_pos hs]
      refine ⟨placeOf c, ?_, ?_, rel.alloc alloc, ?_⟩
      · rw [stack]
        change some _ = some (BitVec.ofNat 64 (c.data + size) - POfs.repr (size : Int))
        rw [show POfs.repr (size : Int) = BitVec.ofNat 64 size from ofInt_natCast size, BitVec.ofNat_add, BitVec.add_sub_cancel]
      · rw [hl]
        exact checkWorld_ok world pos (show mid < 2 ^ 64 by omega) rfl
      · exact (below.alloc (data' := c.data + size) code dle (by omega) alloc stack (by omega)).layout pos pos' code (by omega) room
  · contradiction

theorem load_loaded (h : load p lo size = some r) (hl : lib.entry = r.entry) :
    Loaded (Reserved r.lo r.mid) r.image lib size p r.start := by
  obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.mp h
  exact build_loaded h hl

/-- The other registers may hold anything. -/
theorem Loaded.registers {fixed : Address → Prop} {img : Image} {size : Int} {s s' : MState} (h : Loaded fixed img lib size p s)
    (pc : s'.pc = s.pc) (sp : s'.sp = s.sp) (link : s'.x 30 = 0) (mem : s'.mem = s.mem) : Loaded fixed img lib size p s' :=
  ⟨by rw [pc]; exact h.main, link, by rw [sp]; exact h.aligned, by rw [sp, mem]; exact h.memory⟩

/-- A library without functions, for programs that declare none. -/
def closed (r : Loading) : Library := ⟨r.entry, fun _ _ _ _ => False⟩

theorem closed_faithful [ExternalCalls] (abi : Archi.AbiKind) (fixed : Address → Prop) (img : Image) (h : externals ge = []) :
    Faithful abi fixed img (closed r) ge := by
  refine ⟨?_, fun h => h.elim, fun h => h.elim⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf
  have := mem_externals hf
  rw [h] at this
  contradiction

end LCC.AArch64.Machine
