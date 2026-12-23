/- Preservation of the global environment and of initialized memory by
   ARM Stacking, and the typing check that its success implies. -/
import LCC.ARM.Stacking
import LCC.ARM.Lineartyping

namespace LCC.ARM.Stacking

open Genv

abbrev LDef := Ident × Globdef Linear.Fundef Unit
abbrev MDef := Ident × Globdef Mach.Fundef Unit

inductive DefMatch (cfg : Config) : LDef → MDef → Prop where
  | func (id : Ident) (f : Linear.Fundef) (tf : Mach.Fundef) (h : transf_fundef cfg f = .ok tf) :
      DefMatch cfg (id,.Gfun f) (id,.Gfun tf)
  | glob (id : Ident) (g : Globvar Unit) : DefMatch cfg (id,.Gvar g) (id,.Gvar g)

variable {cfg : Config} {p : Linear.Program} {tp : Mach.Program}

theorem transf_program_inv (h : transf_program cfg p = .ok tp) :
    tp.prog_main = p.prog_main ∧ tp.prog_public = p.prog_public ∧
    ListForall2 (DefMatch cfg) p.prog_defs tp.prog_defs := by
  unfold transf_program at h
  obtain ⟨gl,hgl,he⟩ := Res.bind_inversion h
  cases he
  refine ⟨rfl,rfl,ListForall2.imply ?_ (Res.mmap_inversion _ hgl)⟩
  rintro ⟨id,d⟩ t ht
  cases d with
  | Gfun f =>
    simp only [transf_globdef] at ht
    split at ht <;> try contradiction
    cases ht
    exact .func _ _ _ (by assumption)
  | Gvar g => cases ht; exact .glob _ _

structure EnvMatch (cfg : Config) (ge : Linear.genv) (te : Mach.genv) : Prop where
  pub : te.pub = ge.pub
  names : te.names = ge.names
  fresh : te.next = ge.next
  volatile : ∀ b, te.block_is_volatile b = ge.block_is_volatile b
  funcs : ∀ b f, ge.find_funct_ptr b = some f →
    ∃ tf, te.find_funct_ptr b = some tf ∧ transf_fundef cfg f = .ok tf

theorem EnvMatch.symbols {ge : Linear.genv} {te : Mach.genv} (h : EnvMatch cfg ge te) :
    te.symbols = ge.symbols := by
  funext id
  exact congrArg (PTree.get id) h.names

theorem EnvMatch.senv {ge : Linear.genv} {te : Mach.genv} (h : EnvMatch cfg ge te) :
    te.toSenv = ge.toSenv := by simp [toSenv,h.symbols,h.pub,funext h.volatile]

theorem EnvMatch.add {ge : Linear.genv} {te : Mach.genv} (h : EnvMatch cfg ge te)
    {d : LDef} {td : MDef} (hm : DefMatch cfg d td) :
    EnvMatch cfg (ge.add_global d) (te.add_global td) := by
  constructor
  · exact h.pub
  · cases hm <;> simp [add_global,h.names,h.fresh]
  · exact congrArg Pos.succ h.fresh
  · intro b
    simp only [block_is_volatile,add_global,PTree.gsspec,h.fresh]
    by_cases hb : b = ge.next <;> simp only [hb,↓reduceIte]
    · cases hm <;> rfl
    · exact h.volatile b
  · intro b f
    simp only [find_funct_ptr,add_global,PTree.gsspec,h.fresh]
    by_cases hb : b = ge.next <;> simp only [hb,↓reduceIte]
    · cases hm with
      | func id f tf hf =>
        intro e
        cases e
        exact ⟨tf,rfl,hf⟩
      | glob => intro e; contradiction
    · exact h.funcs b f

theorem globalenv_preserved (h : transf_program cfg p = .ok tp) :
    EnvMatch cfg (globalenv p) (globalenv tp) := by
  have aux {l tl} (hl : ListForall2 (DefMatch cfg) l tl) (g : Linear.genv) (t : Mach.genv)
      (hg : EnvMatch cfg g t) : EnvMatch cfg (l.foldl add_global g) (tl.foldl add_global t) := by
    induction hl generalizing g t with
    | nil => exact hg
    | cons hd _ ih => exact ih _ _ (hg.add hd)
  apply aux (transf_program_inv h).2.2
  exact ⟨(transf_program_inv h).2.1,rfl,rfl,fun _ => rfl,by
    intro b f hf
    simp [find_funct_ptr,empty] at hf⟩

theorem init_mem_preserved (h : transf_program cfg p = .ok tp) :
    init_mem cfg tp = init_mem cfg p := by
  have aux {l tl} (hl : ListForall2 (DefMatch cfg) l tl) (syms : Symbols) (m : Mem) :
      tl.foldlM (alloc_global cfg syms) m = l.foldlM (alloc_global cfg syms) m := by
    induction hl generalizing m with
    | nil => rfl
    | cons hd _ ih =>
      simp only [List.foldlM_cons]
      cases hd <;> simp only [alloc_global] <;> exact congrArg (fun k => _ >>= k) (funext ih)
  rw [init_mem,init_mem,(globalenv_preserved h).symbols]
  exact aux (transf_program_inv h).2.2 _ _

theorem public_preserved (h : transf_program cfg p = .ok tp) (id : Ident) :
    (Adapter.symbols tp).public_symbol id = (Adapter.symbols p).public_symbol id := by
  have env := globalenv_preserved h
  rw [Adapter.public_lookup,Adapter.public_lookup,env.symbols,env.pub]

/-- Stacking checks every internal function, so its input is well typed. -/
theorem wt_source (h : transf_program cfg p = .ok tp) : Lineartyping.wt_program cfg p := by
  have aux {l tl} (hl : ListForall2 (DefMatch cfg) l tl) :
      ∀ id fd, (id,Globdef.Gfun fd) ∈ l → Lineartyping.wt_fundef cfg fd := by
    induction hl with
    | nil => intro _ _ h; cases h
    | cons hd _ ih =>
      intro id fd m
      rcases List.mem_cons.mp m with e|m
      · subst e
        cases hd with | func _ _ tf t =>
        cases fd with
        | External => trivial
        | Internal f =>
          simp only [transf_fundef,transf_partial_fundef] at t
          cases e : transf_function cfg f with
          | error => simp [e] at t
          | ok tf => exact (transf_function_inv e).1
      · exact ih id fd m
  exact aux (transf_program_inv h).2.2

theorem funsig_preserved {f : Linear.Fundef} {tf : Mach.Fundef} (h : transf_fundef cfg f = .ok tf) :
    Mach.funsig tf = Linear.funsig f := by
  cases f with
  | External ef => cases h; rfl
  | Internal f =>
    simp only [transf_fundef,transf_partial_fundef] at h
    cases e : transf_function cfg f with
    | error => simp [e] at h
    | ok tf =>
      simp [e] at h
      subst h
      obtain ⟨_,_,rfl⟩ := transf_function_inv e
      rfl

end LCC.ARM.Stacking
