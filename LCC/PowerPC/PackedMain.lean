/-
  A verified entry point for a closed integer main sharing a text section
  with any other accepted leaves. The host supplies invocation and return
  via the LR convention. No loader or operating system is assumed.
-/
import LCC.PowerPC.Textproof
import LCC.PowerPC.MainTargetproof

namespace LCC.PowerPC.Main

def compileText (c : Config) (p : Cminor.program) : Option (Text.Section c) :=
  (compile p).bind fun _ => Text.compile c p

theorem packed_lookup (c : Config) (p : Cminor.program) (sec : Text.Section c)
    (bytes : List Byte) (h : compile p = some bytes) (ht : Text.compile c p = some sec) :
    Text.lookup sec p.prog_main = some ⟨.words 0,bytes⟩ := by
  unfold compile at h
  split at h
  next =>
    dsimp only at h
    split at h
    next => contradiction
    next b hsym =>
      split at h
      next f hfun =>
        split at h
        next hf =>
          apply (Text.lookup_iff _ _ _ _ _ ht).mpr
          refine ⟨f,?_,?_⟩
          · simp only [Text.resolve,hsym,hfun,bind,Option.bind_some]
          · have hlong : signature_main ≠ Long.sig := by decide
            have hselect : signature_main ≠ Select.sig := by decide
            have hload : signature_main ≠ Loads.sig := by decide
            have hstore : signature_main ≠ Stores.sig := by decide
            simp only [Backend.compile,hf.1,hlong,hselect,hload,hstore,↓reduceIte,hf.2,h]
            rfl
        next => contradiction
      next => contradiction
  next => contradiction

theorem invoke_lookup (c : Config) (sec : Text.Section c) (id : Ident) (bytes : List Byte)
    (e : Backend.Entry c) (m : Target.Memory c.target) (rs : Asm.Regset)
    (hs : Text.lookup sec id = some ⟨.words 0,bytes⟩)
    (hr : Encoding.runBytes bytes e.words = some rs) :
    Text.invoke sec id e m = some (.Vint (rs 3),m) := by
  unfold Text.invoke
  rw [hs]
  change (Encoding.runBytes bytes e.words).map (fun r => (Val.Vint (r 3),m)) = _
  rw [hr]
  rfl

theorem compileText_execute (c : Config) (p : Cminor.program) (sec : Text.Section c)
    (h : compileText c p = some sec) (e : Backend.Entry c) (m : Target.Memory c.target) :
    ∃ n fuel m', Text.invoke sec p.prog_main e m = some (.Vint n,m) ∧
      Target.Cminor.execute c.target p fuel = some (n,m') := by
  obtain ⟨bytes,hmain,ht⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rs,hr,_,fuel,m',he⟩ := compile_execute c p bytes hmain e.words
  exact ⟨rs 3,fuel,m',invoke_lookup c sec _ bytes e m rs (packed_lookup c p sec bytes hmain ht) hr,he⟩

end LCC.PowerPC.Main

namespace LCC.PowerPC.Compiler

variable [CompilerOptions] [SimplExpr.FreshIdentOracle]

/-- Restrict companion functions to scalar parameters and pure return
    expressions. No pointers, layout queries, calls or local variables.
    Each lowered definition must also pass its own Cminor compiler. -/
def scalarType : Ctypes.type → Bool
  | .Tint .. | .Tlong .. | .Tfloat .. => true
  | _ => false

def scalarExpr (params : List Ident) : Csyntax.expr → Bool
  | .Eval (.Vint _) ty | .Eval (.Vlong _) ty | .Eval (.Vfloat _) ty | .Eval (.Vsingle _) ty =>
      scalarType ty
  | .Evalof (.Evar x xty) ty => params.contains x && scalarType xty && scalarType ty
  | .Eunop _ a ty | .Ecast a ty => scalarType ty && scalarExpr params a
  | .Ebinop _ a b ty => scalarType ty && scalarExpr params a && scalarExpr params b
  | _ => false

def scalarBody (params : List Ident) : Csyntax.statement → Bool
  | .Sreturn (some a) => scalarExpr params a
  | .Sskip => true
  | .Ssequence a b => scalarBody params a && scalarBody params b
  | _ => false

def textDecl (entry : Ident) (d : Ident × Globdef Csyntax.fundef Ctypes.type) : Bool :=
  match d.2 with
  | .Gfun (.Internal f) =>
      if d.1 = entry then supportedDecl entry d else
        f.fn_vars.isEmpty && f.fn_params.all (fun p => scalarType p.2) &&
        scalarType f.fn_return && scalarBody (f.fn_params.map Prod.fst) f.fn_body
  | .Gfun (.External ..) => true
  | .Gvar _ => false

def compileText (c : Config) (p : Csyntax.program) : Option (Text.Section c) :=
  if p.prog_defs.all (textDecl p.prog_main) then (lower p).bind (Main.compileText c)
  else none

theorem lower_main (p : Csyntax.program) (q : Cminor.program)
    (h : lower p = some q) : q.prog_main = p.prog_main := by
  simp only [lower, bind, Option.bind_eq_some_iff] at h
  obtain ⟨p₁, h₁, p₂, h₂, p₃, h₃, h₄⟩ := h
  have a : p₁.prog_main = p.prog_main :=
    (SimplExprproof.transf_program_match (success_eq h₁)).1.2.1
  have b : p₂.prog_main = p₁.prog_main :=
    (SimplLocalsproof.match_transf_program (success_eq h₂)).1.2.1
  have d : p₃.prog_main = p₂.prog_main :=
    (Cshmgenproof.transf_program_match (success_eq h₃)).2.1
  have e : q.prog_main = p₃.prog_main :=
    (Cminorgenproof.transf_program_match (success_eq h₄)).2.1
  exact e.trans (d.trans (b.trans a))

/-- Source behavior improvement, the selected target's interpreter and
    execution from the packed bytes all refer to one return code. -/
theorem compileText_correct [ExternalCalls] (c : Config) (p : Csyntax.program)
    [Cstrategy.StrategyDecisions (Csem.globalenv p)]
    (sec : Text.Section c) (h : compileText c p = some sec)
    (e : Backend.Entry c) (m : Target.Memory c.target) :
    ∃ q n fuel m' beh, lower p = some q ∧ Text.invoke sec p.prog_main e m = some (.Vint n,m) ∧
      Target.Cminor.execute c.target q fuel = some (n,m') ∧
      ProgramBehaves (Csem.semantics p) beh ∧ behavior_improves beh (.Terminates E0 n) := by
  unfold compileText at h
  split at h
  next =>
    obtain ⟨q,hq,hp⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bytes,hmain,ht⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨rs,hr,_,hb⟩ := Main.compile_correct q bytes hmain e.words
    obtain ⟨beh,hbeh,himp⟩ :=
      backward_simulation_behavior_improves (lower_correct p q hq) hb
    obtain ⟨rs',hr',_,fuel,m',he⟩ := Main.compile_execute c q bytes hmain e.words
    have heq := Option.some.inj (hr.symm.trans hr')
    subst rs'
    have hread := Main.packed_lookup c q sec bytes hmain ht
    rw [lower_main p q hq] at hread
    exact ⟨q,rs 3,fuel,m',beh,hq,Main.invoke_lookup c sec _ bytes e m rs hread hr,he,hbeh,himp⟩
  next => contradiction

/-- For safe source programs the packed main returns exactly a source
    result. The selected Cminor interpreter has the same return code. -/
theorem compileText_safe [ExternalCalls] (c : Config) (p : Csyntax.program)
    [Cstrategy.StrategyDecisions (Csem.globalenv p)]
    (sec : Text.Section c) (h : compileText c p = some sec)
    (hsafe : ∀ beh, ProgramBehaves (Csem.semantics p) beh → not_wrong beh)
    (e : Backend.Entry c) (m : Target.Memory c.target) :
    ∃ q n fuel m', lower p = some q ∧ Text.invoke sec p.prog_main e m = some (.Vint n,m) ∧
      Target.Cminor.execute c.target q fuel = some (n,m') ∧
      ProgramBehaves (Csem.semantics p) (.Terminates E0 n) := by
  obtain ⟨q,n,fuel,m',beh,hq,hi,he,hb,himp⟩ := compileText_correct c p sec h e m
  refine ⟨q,n,fuel,m',hq,hi,he,?_⟩
  rcases himp with heq | ⟨_, hwrong, _⟩
  · exact heq ▸ hb
  · have h := hsafe beh hb
    rw [hwrong] at h
    exact False.elim h

/-- Calls of companion functions are related to their actual target Cminor
    bodies. This is distinct from the source behavior result for main. -/
theorem invoke_correct (c : Config) (p : Csyntax.program) (sec : Text.Section c)
    (h : compileText c p = some sec) (id : Ident) (e : Backend.Entry c)
    (m : Target.Memory c.target) (k : Cminor.Cont) (eff : Target.Cminor.Effects)
    (v : Val) (after : Target.Memory c.target)
    (hr : Text.invoke sec id e m = some (v,after)) :
    ∃ q f image final, lower p = some q ∧ Text.resolve q id = some f ∧
      Text.lookup sec id = some image ∧ Stores.SameCaller m.raw final after.raw ∧
      Leaf.steps c.target eff (Genv.globalenv q)
        (.Callstate (.Internal f) (Backend.args e image.mode) k m.raw)
        E0 (.Returnstate v (Cminor.call_cont k) final) := by
  unfold compileText at h
  split at h
  next =>
    obtain ⟨q,hq,hp⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,ht⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨f,image,final,hf,hi,hm,hs⟩ := Text.invoke_correct q sec id e m k eff v after ht hr
    exact ⟨q,f,image,final,hq,hf,hi,hm,hs⟩
  next => contradiction

end LCC.PowerPC.Compiler
