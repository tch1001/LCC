/-
  Four-pass preservation of the information needed to initialize a Cminor
  program. The proof includes symbolic relocations and allocation failure,
  and does not depend on the deployed pointer width.
-/
import LCC.Target.SimplExprBackend

namespace LCC.Target

universe u
variable {F V G W H X : Type u}

/-- Information shared by programs before and after lowering. -/
structure GlobalAgreement (t : Target) (p : Program F V) (q : Program G W)
    (src : F → Signature) (dst : G → Signature) : Prop where
  main : q.prog_main = p.prog_main
  publicNames : q.prog_public = p.prog_public
  symbols : Senv.equiv (Genv.to_senv (Genv.globalenv p)) (Genv.to_senv (Genv.globalenv q))
  signatures : ∀ b, (Genv.find_funct_ptr (Genv.globalenv q) b).map dst =
    (Genv.find_funct_ptr (Genv.globalenv p) b).map src
  memory : t.initMem q = t.initMem p

namespace GlobalAgreement

variable {t : Target} {p : Program F V} {q : Program G W} {r : Program H X}
  {src : F → Signature} {mid : G → Signature} {dst : H → Signature}

theorem trans (a : GlobalAgreement t p q src mid) (b : GlobalAgreement t q r mid dst) :
    GlobalAgreement t p r src dst :=
  ⟨b.main.trans a.main, b.publicNames.trans a.publicNames,
   ⟨fun id => (b.symbols.1 id).trans (a.symbols.1 id),
    fun id => (b.symbols.2.1 id).trans (a.symbols.2.1 id),
    fun block => (b.symbols.2.2 block).trans (a.symbols.2.2 block)⟩,
   fun block => (b.signatures block).trans (a.signatures block), b.memory.trans a.memory⟩

variable {C : Type u} [Linker C] {mf : C → F → G → Prop} {mv : V → W → Prop} {ctx : C}
  {ge : Genv.T F V} {ge' : Genv.T G W}

omit [Linker C] in
theorem store_equiv (t : Target) (hs : ∀ id, Genv.find_symbol ge' id = Genv.find_symbol ge id)
    (b : Block) (m : Mem) (pos : Int) (il : List InitData) :
    t.storeInitList ge' b m pos il = t.storeInitList ge b m pos il := by
  induction il generalizing m pos with
  | nil => rfl
  | cons i il ih =>
    have he : t.storeInit ge' m b pos i = t.storeInit ge m b pos i := by
      cases i <;> first | rfl | simp only [storeInit, hs]
    simp only [storeInitList, he, ih]

theorem alloc_equiv (t : Target)
    (hm : Genv.match_genvs (match_globdef mf mv ctx) ge ge')
    {g : Ident × Globdef F V} {g' : Ident × Globdef G W}
    (hg : match_ident_globdef mf mv ctx g g') (m : Mem) :
    t.allocGlobal ge' m g' = t.allocGlobal ge m g := by
  obtain ⟨id,x⟩ := g
  obtain ⟨id',y⟩ := g'
  have hd : match_globdef mf mv ctx x y := hg.2
  cases hd with
  | fun_def => rfl
  | var_def h =>
    cases h with
    | @intro a b init ro vo hinfo =>
      have he : ∀ id, Genv.find_symbol ge' id = Genv.find_symbol ge id := hm.mge_symb
      simp only [allocGlobal, store_equiv t he, Genv.perm_globvar]

theorem of_match (t : Target) (h : match_program_gen mf mv ctx p q)
    (sig : ∀ c f g, mf c f g → mid g = src f) :
    GlobalAgreement t p q src mid := by
  have hm := Genv.globalenvs_match mf mv ctx p q h
  refine ⟨h.2.1, h.2.2, Genv.senv_match mf mv ctx p q h, ?_, ?_⟩
  · intro b
    have hd := hm.mge_defs b
    unfold Genv.find_funct_ptr Genv.find_def
    generalize PTree.get b (Genv.globalenv p).genv_defs = x at hd ⊢
    generalize PTree.get b (Genv.globalenv q).genv_defs = y at hd ⊢
    cases hd with
    | none => rfl
    | some hg =>
      cases hg with
      | fun_def _ hf => exact congrArg some (sig _ _ _ hf)
      | var_def => rfl
  · have alloc {xs : List (Ident × Globdef F V)} {ys : List (Ident × Globdef G W)}
        (hl : ListForall2 (match_ident_globdef mf mv ctx) xs ys) (m : Mem) :
        t.allocGlobals (Genv.globalenv q) m ys = t.allocGlobals (Genv.globalenv p) m xs := by
      induction hl generalizing m with
      | nil => rfl
      | cons head _ ih => simp only [allocGlobals, alloc_equiv t hm head, ih]
    exact alloc h.1 Mem.empty

end GlobalAgreement

def sourceSig : Csyntax.fundef → Signature
  | .Internal f => Ctypes.signature_of_type (Ctypes.type_of_params f.fn_params)
      f.fn_return f.fn_callconv
  | .External _ args ret cc => Ctypes.signature_of_type args ret cc

def clightSig : Clight.fundef → Signature
  | .Internal f => Ctypes.signature_of_type (Ctypes.type_of_params f.fn_params)
      f.fn_return f.fn_callconv
  | .External _ args ret cc => Ctypes.signature_of_type args ret cc

private def functionSig : Ctypes.type → Option Signature
  | .Tfunction args ret cc => some (Ctypes.signature_of_type args ret cc)
  | _ => none

private theorem function_source (f : Csyntax.fundef) :
    functionSig (Csyntax.type_of_fundef f) = some (sourceSig f) := by cases f <;> rfl

private theorem function_clight (f : Clight.fundef) :
    functionSig (Clight.type_of_fundef f) = some (clightSig f) := by cases f <;> rfl

variable {t : Target}

theorem SimplExpr.globals [LCC.SimplExpr.FreshIdentOracle]
    {p : Csyntax.program} {q : Clight.program} (h : SimplExpr.translProgram t p = .ok q) :
    GlobalAgreement t (Ctypes.program_of_program p) (Ctypes.program_of_program q)
      sourceSig clightSig := by
  obtain ⟨ce,_,_,hm⟩ := SimplExpr.translProgram_match h
  apply GlobalAgreement.of_match t hm
  intro _ f g hf
  apply Option.some.inj
  rw [← function_clight, ← function_source, SimplExpr.type_preserved hf]

theorem SimplLocals.globals [CompilerOptions]
    {p q : Clight.program} (h : SimplLocals.transfProgram t p = .ok q) :
    GlobalAgreement t (Ctypes.program_of_program p) (Ctypes.program_of_program q)
      clightSig clightSig := by
  obtain ⟨g, hg, he⟩ := Res.bind_inversion h
  cases he
  apply GlobalAgreement.of_match t
    (match_transform_partial_program (SimplLocals.transfFundef t) _ _ hg)
  intro _ f g hf
  apply Option.some.inj
  rw [← function_clight, ← function_clight, SimplLocals.signature_preserved hf]

theorem Cshmgen.globals {p : Clight.program} {q : Csharpminor.program}
    (h : Cshmgen.translProgram t p = .ok q) :
    GlobalAgreement t (Ctypes.program_of_program p) q clightSig t.csharpminorSig := by
  obtain ⟨ce, _, hq⟩ := Res.bind_inversion h
  let mf := fun (_ : Clight.program) f g => ∃ i, Cshmgen.translFundef ce i f = .ok g
  let mv := fun (_ : Ctypes.type) (_ : Unit) => True
  have hm := match_transform_partial_program2 mf mv (Cshmgen.translFundef ce)
    LCC.Cshmgen.transl_globvar p (Ctypes.program_of_program p) q hq
    (fun i _ _ hi => ⟨i, hi⟩) (fun _ _ _ _ => trivial)
  apply GlobalAgreement.of_match t hm
  rintro _ f g ⟨id,hf⟩
  cases f with
  | Internal fn => exact Cshmgen.sig_preserved hf rfl
  | External ef args ret cc => exact Cshmgen.sig_preserved hf rfl

theorem Cminorgen.globals {p : Csharpminor.program} {q : LCC.Cminor.program}
    (h : Cminorgen.translProgram t p = .ok q) :
    GlobalAgreement t p q t.csharpminorSig t.cminorSig :=
  GlobalAgreement.of_match t (match_transform_partial_program (Cminorgen.translFundef t) p q h)
    (fun _ _ _ hf => Cminorgen.sig_preserved hf)

theorem SimplExpr.lower_globals [LCC.SimplExpr.FreshIdentOracle] [CompilerOptions]
    {p : Csyntax.program} {q : LCC.Cminor.program} (h : SimplExpr.lower t p = .ok q) :
    GlobalAgreement t (Ctypes.program_of_program p) q sourceSig t.cminorSig := by
  obtain ⟨a,ha,hs⟩ := Res.bind_inversion h
  obtain ⟨b,hb,hs⟩ := Res.bind_inversion hs
  obtain ⟨c,hc,hq⟩ := Res.bind_inversion hs
  exact ((SimplExpr.globals ha).trans (SimplLocals.globals hb)).trans
    ((Cshmgen.globals hc).trans (Cminorgen.globals hq))

/-- Check Cminor entry requirements directly on a Csyntax unit. This
    compares the machine signature. Csem can additionally distinguish
    source types that lower to identical machine signatures. -/
def sourceEntry (t : Target) (p : Csyntax.program) : Option Mem := do
  let ast := Ctypes.program_of_program p
  let ge := Genv.globalenv ast
  let m ← t.initMem ast
  let b ← Genv.find_symbol ge ast.prog_main
  let sig ← (Genv.find_funct_ptr ge b).map sourceSig
  if sig = signature_main then some m else none

def Cminor.stateMemory : LCC.Cminor.State → Mem
  | .State _ _ _ _ _ m | .Callstate _ _ _ m | .Returnstate _ _ m => m

theorem SimplExpr.lower_entry [LCC.SimplExpr.FreshIdentOracle] [CompilerOptions]
    {p : Csyntax.program} {q : LCC.Cminor.program} (h : SimplExpr.lower t p = .ok q) :
    (Cminor.initial t q).map Cminor.stateMemory = sourceEntry t p := by
  have hg := lower_globals h
  let ast := Ctypes.program_of_program p
  have hs : ∀ id, Genv.find_symbol (Genv.globalenv q) id =
      Genv.find_symbol (Genv.globalenv ast) id := hg.symbols.1
  unfold Cminor.initial sourceEntry
  simp only [hg.main, hg.memory, hs, ← hg.signatures]
  cases t.initMem ast with
  | none => rfl
  | some m =>
    cases Genv.find_symbol (Genv.globalenv ast) ast.prog_main with
    | none => rfl
    | some b =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases Genv.find_funct_ptr (Genv.globalenv q) b with
      | none => rfl
      | some f =>
        by_cases he : t.cminorSig f = signature_main <;> simp [he, Cminor.stateMemory]

end LCC.Target
