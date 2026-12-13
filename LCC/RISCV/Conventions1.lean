/- LCC — CompCert riscV/Conventions1.v. Offsets are in 32-bit words. -/
import LCC.RISCV.Machregs

namespace LCC.RISCV

def resultRegs (t : Model) : Typ → Rpair MReg
  | .Tint | .Tany32 => .One (.int 5)
  | .Tfloat | .Tsingle | .Tany64 => .One (.fp 10)
  | .Tlong => if t.ptr64 then .One (.int 5) else .Twolong (.int 6) (.int 5)

def loc_result (t : Model) (s : Signature) := resultRegs t (t.proj_sig_res s)

theorem loc_result_type (t : Model) (s : Signature) :
    subtype (t.proj_sig_res s) (typ_rpair (MReg.regType t) (loc_result t s)) = true := by
  unfold loc_result
  cases t <;> cases Model.proj_sig_res _ s <;> rfl

theorem loc_result_caller_save (t : Model) (s : Signature) :
    forall_rpair (fun r => r.isCalleeSave = false) (loc_result t s) := by
  unfold loc_result
  cases t <;> cases Model.proj_sig_res _ s <;> first | rfl | exact ⟨rfl, rfl⟩

theorem loc_result_pair (t : Model) (s : Signature) (hi lo : MReg)
    (h : loc_result t s = .Twolong hi lo) :
    hi ≠ lo ∧ t.proj_sig_res s = .Tlong ∧ subtype .Tint (hi.regType t) ∧
    subtype .Tint (lo.regType t) ∧ t.ptr64 = false := by
  unfold loc_result at h
  generalize t.proj_sig_res s = ty at h ⊢
  cases t <;> cases ty <;> simp [resultRegs, Model.ptr64, Model.target, Target.ptr64] at h
  obtain ⟨rfl, rfl⟩ := h
  decide

theorem loc_result_exten (t : Model) (s₁ s₂ : Signature) (h : s₁.sig_res = s₂.sig_res) :
    loc_result t s₁ = loc_result t s₂ := by
  simp [loc_result, Model.proj_sig_res, h]

def slotWords : Typ → Nat
  | .Tlong | .Tfloat | .Tany64 => 2
  | _ => 1

def aligned (n a : Nat) := ((n + a - 1) / a) * a

theorem aligned_dvd (n a : Nat) : a ∣ aligned n a := Nat.dvd_mul_left _ _

theorem aligned_le (n a : Nat) (h : 0 < a) : n ≤ aligned n a := by
  have hmod := Nat.mod_lt (n + a - 1) h
  have heq := Nat.mod_add_div (n + a - 1) a
  unfold aligned
  rw [Nat.mul_comm]
  omega

inductive ArgLoc where
  | reg (r : MReg)
  | outgoing (offset : Nat) (ty : Typ)
  deriving DecidableEq, Repr

structure Cursor where
  ri : Nat := 0
  rf : Nat := 0
  ofs : Nat := 0
  deriving DecidableEq, Repr, Inhabited

abbrev Placement := Rpair ArgLoc × Cursor

def stackArg (t : Model) (c : Cursor) (ty : Typ) : Placement :=
  let ofs := aligned c.ofs (slotWords ty)
  (.One (.outgoing ofs ty), { c with ofs := ofs + if t.ptr64 then 2 else slotWords ty })

def intArg (t : Model) (c : Cursor) (ty : Typ) : Placement :=
  match int_param_regs[c.ri]? with
  | some r => (.One (.reg r), { c with ri := c.ri + 1 })
  | none => stackArg t c ty

/-- The extra register f0..f7 denotes an integer-register destination
    for Asmexpand to fix up. A non-variadic RV32 double can straddle
    x17 and the first stack slot. -/
def floatArg (t : Model) (va : Bool) (c : Cursor) (ty : Typ) : Placement :=
  match (if va then [] else float_param_regs)[c.rf]? with
  | some r => (.One (.reg r), { c with rf := c.rf + 1 })
  | none =>
    let pair := !t.ptr64 && slotWords ty == 2
    let ri := if va && pair then aligned c.ri 2 else c.ri
    match float_extra_param_regs[ri]? with
    | some r =>
      (.One (.reg r), { c with
        ri := ri + if t.ptr64 then 1 else slotWords ty
        ofs := if pair && ri == 7 then c.ofs + 1 else c.ofs })
    | none => stackArg t { c with ri } ty

def splitLongArg (va : Bool) (c : Cursor) : Placement :=
  let ri := if va then aligned c.ri 2 else c.ri
  match int_param_regs[ri]?, int_param_regs[ri + 1]? with
  | some lo, some hi => (.Twolong (.reg hi) (.reg lo), { c with ri := ri + 2 })
  | some lo, none =>
    (.Twolong (.outgoing c.ofs .Tint) (.reg lo), { c with ri := ri + 1, ofs := c.ofs + 1 })
  | none, _ =>
    let ofs := aligned c.ofs 2
    (.Twolong (.outgoing (ofs + 1) .Tint) (.outgoing ofs .Tint),
      { c with ri, ofs := ofs + 2 })

def place (t : Model) (va : Bool) (c : Cursor) (ty : Typ) : Placement :=
  match ty with
  | .Tlong => if t.ptr64 then intArg t c ty else splitLongArg va c
  | .Tint | .Tany32 => intArg t c ty
  | .Tsingle | .Tfloat | .Tany64 => floatArg t va c ty

def loc_arguments_rec (t : Model) : List Typ → Int → Cursor → List (Rpair ArgLoc)
  | [], _, _ => []
  | ty :: tys, fixed, c =>
    let p := place t (decide (fixed ≤ 0)) c ty
    p.1 :: loc_arguments_rec t tys (fixed - 1) p.2

def fixed_arguments (s : Signature) : Int := s.sig_cc.cc_vararg.getD s.sig_args.length

def loc_arguments (t : Model) (s : Signature) :=
  loc_arguments_rec t (t.proj_sig_args s) (fixed_arguments s) {}

def acceptable : ArgLoc → Prop
  | .reg r => r.isCalleeSave = false
  | .outgoing ofs ty => slotWords ty ∣ ofs

private theorem argRegs {rs : List MReg} {i : Nat} {r : MReg}
    (h : rs[i]? = some r) (hc : rs.all (fun a => !a.isCalleeSave)) :
    acceptable (.reg r) := by
  have hn := List.all_eq_true.mp hc r (List.mem_of_getElem? h)
  simpa [acceptable] using hn

private theorem stack_ok (t : Model) (c : Cursor) (ty : Typ) :
    forall_rpair acceptable (stackArg t c ty).1 := aligned_dvd _ _

private theorem int_ok (t : Model) (c : Cursor) (ty : Typ) :
    forall_rpair acceptable (intArg t c ty).1 := by
  unfold intArg
  split
  · exact argRegs (by assumption) (by decide)
  · apply stack_ok

private theorem float_ok (t : Model) (va : Bool) (c : Cursor) (ty : Typ) :
    forall_rpair acceptable (floatArg t va c ty).1 := by
  unfold floatArg
  split
  · rename_i r h
    exact argRegs h (by cases va <;> decide)
  · dsimp only
    split
    · rename_i r h
      exact argRegs h (by decide)
    · apply stack_ok

private theorem split_ok (va : Bool) (c : Cursor) :
    forall_rpair acceptable (splitLongArg va c).1 := by
  unfold splitLongArg
  dsimp only
  split
  · rename_i lo hi h₁ h₂
    exact ⟨argRegs h₂ (by decide), argRegs h₁ (by decide)⟩
  · rename_i lo h₁ _
    exact ⟨Nat.one_dvd _, argRegs h₁ (by decide)⟩
  · exact ⟨Nat.one_dvd _, Nat.one_dvd _⟩

theorem place_acceptable (t : Model) (va : Bool) (c : Cursor) (ty : Typ) :
    forall_rpair acceptable (place t va c ty).1 := by
  cases ty <;> simp only [place] <;> first | apply int_ok | apply float_ok | split
  · apply int_ok
  · apply split_ok

theorem loc_arguments_acceptable (t : Model) (s : Signature) {p : Rpair ArgLoc}
    (h : p ∈ loc_arguments t s) : forall_rpair acceptable p := by
  unfold loc_arguments at h
  generalize t.proj_sig_args s = tys, fixed_arguments s = fixed, ({} : Cursor) = c at h
  induction tys generalizing fixed c with
  | nil => simp [loc_arguments_rec] at h
  | cons ty tys ih =>
    simp only [loc_arguments_rec, List.mem_cons] at h
    rcases h with rfl | h
    · apply place_acceptable
    · exact ih _ _ h

theorem loc_arguments_length (t : Model) (s : Signature) :
    (loc_arguments t s).length = s.sig_args.length := by
  suffices ∀ (tys : List Typ) (fixed : Int) (c : Cursor),
      (loc_arguments_rec t tys fixed c).length = tys.length by
    simp [loc_arguments, this, Model.proj_sig_args]
  intro tys
  induction tys with
  | nil => intros; rfl
  | cons ty tys ih => intros; simp [loc_arguments_rec, ih]

theorem loc_arguments_main (t : Model) : loc_arguments t signature_main = [] := rfl

def return_value_needs_normalization (_ : Xtype) := false
def parameter_needs_normalization (_ : Xtype) := false

end LCC.RISCV
