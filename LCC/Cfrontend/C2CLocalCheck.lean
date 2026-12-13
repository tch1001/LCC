/-
  An executable grammar for the local program theorem. All tests are
  syntactic. In particular no output of the translator is inspected.
-/
import LCC.Cfrontend.C2CLocalProgram

namespace LCC.Cfrontend.C2CProof.Direct
open Cparser Driver.FrontendHook

def localInt (ids : List C.ident) : C.exp → Bool
  | .mk (.EConst (.CInt _ .IInt _)) (.TInt .IInt []) => true
  | .mk (.EVar id) (.TInt .IInt []) => decide (id ∈ ids)
  | .mk (.EUnop .Oplus a) (.TInt .IInt [])
  | .mk (.EUnop .Ominus a) (.TInt .IInt [])
  | .mk (.EUnop .Onot a) (.TInt .IInt [])
  | .mk (.EUnop .Olognot a) (.TInt .IInt [])
  | .mk (.ECast (.TInt .IInt []) a) (.TInt .IInt []) => localInt ids a
  | .mk (.EBinop op a b (.TInt .IInt [])) (.TInt .IInt []) =>
      (op == .Ocomma || op == .Ologand || op == .Ologor || (C2C.convertBinaryOp op).isSome)
        && localInt ids a && localInt ids b
  | .mk (.EConditional a b c) (.TInt .IInt []) => localInt ids a && localInt ids b && localInt ids c
  | _ => false

variable {ids : List C.ident} {Γ : Scope}

private theorem lookup_scope (he : Γ.map Prod.fst = ids) {id : C.ident}
    (h : decide (id ∈ ids)) : ∃ i, (id, i) ∈ Γ := by
  have hh : id ∈ Γ.map Prod.fst := by rw [he]; exact of_decide_eq_true h
  obtain ⟨⟨id', i⟩, hm, hx⟩ := List.mem_map.mp hh
  change id' = id at hx
  subst id
  exact ⟨_, hm⟩

theorem localInt_sound {a : C.exp} (he : Γ.map Prod.fst = ids) (h : localInt ids a) :
    ScopedInt Γ a := by
  fun_induction localInt ids a
  · exact .closed (.literal _ _)
  · obtain ⟨_, hi⟩ := lookup_scope he h
    exact .var hi
  · rename_i ih; exact .plus (ih h)
  · rename_i ih; exact .unary .neg (ih h)
  · rename_i ih; exact .unary .bitnot (ih h)
  · rename_i ih; exact .unary .lognot (ih h)
  · rename_i ih; exact .cast (ih h)
  · rename_i op a b ih₁ ih₂
    simp only [Bool.and_eq_true] at h
    have ha := ih₁ h.1.2
    have hb := ih₂ h.2
    have ho := h.1.1
    cases hx : C2C.convertBinaryOp op with
    | some op' => exact .binary hx ha hb
    | none =>
      rw [hx] at ho
      cases op <;> first | contradiction | exact .comma ha hb | exact .logand ha hb | exact .logor ha hb
  · rename_i ih₁ ih₂ ih₃
    simp only [Bool.and_eq_true] at h
    exact .cond (ih₁ h.1.1) (ih₂ h.1.2) (ih₃ h.2)
  · contradiction

def localEffect (ids : List C.ident) (a : C.exp) : Bool :=
  localInt ids a ||
    match a with
    | .mk (.EBinop .Oassign (.mk (.EVar id) (.TInt .IInt [])) rhs (.TInt .IInt []))
        (.TInt .IInt []) => decide (id ∈ ids) && localInt ids rhs
    | .mk (.EBinop op (.mk (.EVar id) (.TInt .IInt [])) rhs (.TInt .IInt []))
        (.TInt .IInt []) =>
        decide (id ∈ ids) && (C2C.convertBinaryAssignOp op).isSome && localInt ids rhs
    | .mk (.EUnop op (.mk (.EVar id) (.TInt .IInt []))) (.TInt .IInt []) =>
        decide (id ∈ ids) && (CSemantics.stepOp op).isSome
    | _ => false

theorem scopedEffect_of_check {a : C.exp} (he : Γ.map Prod.fst = ids) (h : localEffect ids a) :
    ScopedEffect Γ a := by
  unfold localEffect at h
  rcases Bool.or_eq_true _ _ |>.mp h with h | h
  · exact .discard (localInt_sound he h)
  split at h <;> try simp only [Bool.and_eq_true] at h
  · obtain ⟨_, hi⟩ := lookup_scope he h.1
    exact .assign hi (localInt_sound he h.2)
  · obtain ⟨_, hi⟩ := lookup_scope he h.1.1
    obtain ⟨_, hop⟩ := Option.isSome_iff_exists.mp h.1.2
    exact .compound hi hop (localInt_sound he h.2)
  · obtain ⟨_, hi⟩ := lookup_scope he h.1
    exact .step hi h.2
  · contradiction

theorem localEffect_sound {a : C.exp} (he : Γ.map Prod.fst = ids) (h : localEffect ids a)
    (loc : C.location) : ScopedStmt Γ (.mk (.Sdo a) loc) := by
  cases scopedEffect_of_check he h with
  | discard ha => exact .discard _ ha
  | assign hi ha => exact .assign _ hi ha
  | compound hi hop ha => exact .compound _ hi hop ha
  | step hi hop => exact .step _ hi hop

def localArm (ids : List C.ident) : C.stmt → Bool
  | .mk .Sskip _ | .mk .Sbreak _ => true
  | .mk (.Sdo a) _ => localEffect ids a
  | .mk (.Sreturn (some a)) _ => localInt ids a
  | .mk (.Sseq s t) _ => localArm ids s && localArm ids t
  | _ => false

theorem localArm_sound {s : C.stmt} (he : Γ.map Prod.fst = ids) (h : localArm ids s) :
    ScopedArm Γ s := by
  fun_induction localArm ids s
  · exact .skip _
  · exact .stop _
  · exact .effect _ (scopedEffect_of_check he h)
  · exact .ret _ (localInt_sound he h)
  · rename_i ih₁ ih₂
    simp only [Bool.and_eq_true] at h
    exact .seq _ (ih₁ h.1) (ih₂ h.2)
  · contradiction

def localLabel : C.slabel → Bool
  | .Scase .. | .Sdefault => true
  | _ => false

theorem localLabel_sound {lbl : C.slabel} (h : localLabel lbl) : ∃ op key, Label lbl op key := by
  cases lbl with
  | Scase a n => exact ⟨_, _, .caseOf a n⟩
  | Sdefault => exact ⟨_, _, .fallback⟩
  | Slabel => contradiction

def localSwitch (ids : List C.ident) : C.stmt → Bool
  | .mk .Sskip _ => true
  | .mk (.Slabeled lbl s) _ => localLabel lbl && localArm ids s
  | .mk (.Sseq (.mk (.Slabeled lbl s) _) t) _ =>
      localLabel lbl && localArm ids s && localSwitch ids t
  | _ => false

theorem localSwitch_sound {s : C.stmt} (he : Γ.map Prod.fst = ids) (h : localSwitch ids s) :
    ScopedSwitch Γ s := by
  fun_induction localSwitch ids s
  · exact .empty _
  · simp only [Bool.and_eq_true] at h
    obtain ⟨_, _, hl⟩ := localLabel_sound h.1
    exact .one _ hl (localArm_sound he h.2)
  · rename_i ih
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, _, hl⟩ := localLabel_sound h.1.1
    exact .more _ _ hl (localArm_sound he h.1.2) (ih h.2)
  · contradiction

def localStmt (ids : List C.ident) : C.stmt → Bool
  | .mk .Sskip _ => true
  | .mk (.Sdo a) _ => localEffect ids a
  | .mk (.Sreturn (some a)) _ => localInt ids a
  | .mk (.Sseq s t) _ => localStmt ids s && localStmt ids t
  | .mk (.Sswitch a body) _ => localInt ids a && localSwitch ids body
  | .mk (.Sif a s t) _ => localInt ids a && localStmt ids s && localStmt ids t
  | _ => false

theorem localStmt_sound {s : C.stmt} (he : Γ.map Prod.fst = ids) (h : localStmt ids s) :
    ScopedStmt Γ s := by
  fun_induction localStmt ids s
  · exact .skip _
  · exact localEffect_sound he h _
  · exact .ret _ (localInt_sound he h)
  · rename_i ih₁ ih₂
    simp only [Bool.and_eq_true] at h
    exact .seq _ (ih₁ h.1) (ih₂ h.2)
  · simp only [Bool.and_eq_true] at h
    exact .switch _ (localInt_sound he h.1) (localSwitch_sound he h.2)
  · rename_i ih₁ ih₂
    simp only [Bool.and_eq_true] at h
    exact .branch _ (localInt_sound he h.1.1) (ih₁ h.1.2) (ih₂ h.2)
  · contradiction

def localIdentifiers : List C.decl → Option (List C.ident)
  | [] => some []
  | .mk .Storage_auto id (.TInt .IInt []) none :: ds => do
      return id :: (← localIdentifiers ds)
  | _ => none

theorem localIdentifiers_sound {ds : List C.decl} (h : localIdentifiers ds = some ids) :
    ds = ids.map localDecl := by
  fun_induction localIdentifiers ds generalizing ids
  · cases h; rfl
  · rename_i ih
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨ids, h, rfl⟩ := h
    rw [ih h]
    rfl
  · contradiction

def localBody (ds : List C.decl) (s : C.stmt) : Bool :=
  match localIdentifiers ds with
  | none => false
  | some ids => decide (ids.map C.ident.name).Nodup && decide (ids.map C.ident.stamp).Nodup &&
      localStmt ids s

theorem localBody_sound {ds : List C.decl} {s : C.stmt} (h : localBody ds s) :
    ∃ ids, ds = ids.map localDecl ∧ LocalBody ids s := by
  unfold localBody at h
  split at h
  · contradiction
  next ids he =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨ids, localIdentifiers_sound he, h.1.1, h.1.2, fun _ hΓ => localStmt_sound hΓ h.2⟩

/-- Check the source syntax, declaration freshness and occurrence binding.
    No source or target evaluator is called by this predicate. -/
def localProgram : C.program → Bool
  | [⟨.Gfundef ⟨.Storage_default, false, ⟨"main", _⟩, [], .TInt .IInt [], [], false, ds, s⟩, _⟩] =>
      localBody ds s
  | g :: xs => prototype g && localProgram xs
  | [] => false

theorem localProgram_sound {p : C.program} (h : localProgram p) : LocalProgram p := by
  fun_induction localProgram p
  · obtain ⟨ids, rfl, hb⟩ := localBody_sound h
    exact .unit _ _ hb
  · rename_i ih
    simp only [Bool.and_eq_true] at h
    exact .extern h.1 (ih h.2)
  · contradiction

/-- The regularity condition is discharged by the actual driver, whose
    atom table starts empty. All flags other than the entry name are free. -/
theorem convertLocal_correct [ExternalCalls] {p : C.program} {r : Int32}
    (hp : localProgram p) (hv : CSemantics.evalProgram p = some r)
    (events : List Unblock.DebugEvent) (st : C2C.State)
    (ha : st.atoms = {}) (hname : st.flags.main_function_name = "main")
    (d : Diagnostics.DiagState) :
    ∃ tp st', C2C.convertProgramWithDebugEvents initialEnvironment.1 C2C.process_pragma
        events p st d = .ok ((tp, st'), d.reset) ∧
      ∀ beh, ProgramBehaves (Csem.semantics tp) beh ↔ beh = .Terminates E0 r :=
  convertLocalProgram_correct (localProgram_sound hp) hv events st
    (by rw [ha]; exact Regular.empty) hname d

end LCC.Cfrontend.C2CProof.Direct
