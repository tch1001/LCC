/- Preservation of the complete ARM global environment interface and
   initialized memory under successful Mach-to-assembly translation. -/
import LCC.ARM.Asmgenproof

namespace LCC.ARM.Asmgen

open Genv

abbrev MDef := Ident × Globdef Mach.Fundef Unit
abbrev ADef := Ident × Globdef Asm.Fundef Unit

inductive DefMatch (cfg : Config) : MDef → ADef → Prop where
  | func (id : Ident) (f : Mach.Fundef) (tf : Asm.Fundef) (h : transf_fundef cfg f = .ok tf) :
      DefMatch cfg (id, .Gfun f) (id, .Gfun tf)
  | glob (id : Ident) (g : Globvar Unit) : DefMatch cfg (id, .Gvar g) (id, .Gvar g)

theorem defs_match {cfg : Config} {p : Mach.Program} {tp : Asm.Program}
    (h : transf_program cfg p = .ok tp) :
    ListForall2 (DefMatch cfg) p.prog_defs tp.prog_defs := by
  apply ListForall2.imply _ (transf_program_inv h).2.2
  rintro ⟨id, d⟩ t ht
  cases d with
  | Gfun f =>
    simp only [transf_globdef] at ht
    split at ht <;> try contradiction
    cases ht
    exact .func _ _ _ (by assumption)
  | Gvar g => cases ht; exact .glob _ _

structure EnvMatch (cfg : Config) (ge : Genv Mach.Fundef) (te : Genv Asm.Fundef) : Prop where
  pub : te.pub = ge.pub
  names : te.names = ge.names
  fresh : te.next = ge.next
  volatile : ∀ b, te.block_is_volatile b = ge.block_is_volatile b
  funcs : ∀ b f, ge.find_funct_ptr b = some f →
    ∃ tf, te.find_funct_ptr b = some tf ∧ transf_fundef cfg f = .ok tf

theorem EnvMatch.add {cfg : Config} {ge : Genv Mach.Fundef} {te : Genv Asm.Fundef}
    (h : EnvMatch cfg ge te) {d : MDef} {td : ADef} (hm : DefMatch cfg d td) :
    EnvMatch cfg (ge.add_global d) (te.add_global td) := by
  constructor
  · exact h.pub
  · cases hm <;> simp [add_global, h.names, h.fresh]
  · exact congrArg Pos.succ h.fresh
  · intro b
    simp only [block_is_volatile, add_global, PTree.gsspec, h.fresh]
    by_cases hb : b = ge.next <;> simp only [hb, ↓reduceIte]
    · cases hm <;> rfl
    · exact h.volatile b
  · intro b f
    simp only [find_funct_ptr, add_global, PTree.gsspec, h.fresh]
    by_cases hb : b = ge.next <;> simp only [hb, ↓reduceIte]
    · cases hm with
      | func id f tf hf =>
        intro e
        cases e
        exact ⟨tf, rfl, hf⟩
      | glob => intro e; contradiction
    · exact h.funcs b f

theorem globalenv_preserved {cfg : Config} {p : Mach.Program} {tp : Asm.Program}
    (h : transf_program cfg p = .ok tp) :
    EnvMatch cfg (globalenv p) (globalenv tp) := by
  have aux {l tl} (hl : ListForall2 (DefMatch cfg) l tl)
      (g : Genv Mach.Fundef) (t : Genv Asm.Fundef) (hg : EnvMatch cfg g t) :
      EnvMatch cfg (l.foldl add_global g) (tl.foldl add_global t) := by
    induction hl generalizing g t with
    | nil => exact hg
    | cons hd _ ih => exact ih _ _ (hg.add hd)
  apply aux (defs_match h)
  exact ⟨(transf_program_inv h).2.1, rfl, rfl, fun _ => rfl, by
    intro b f hf
    simp [find_funct_ptr, empty] at hf⟩

theorem symbol_env_preserved {cfg : Config} {p : Mach.Program} {tp : Asm.Program}
    (h : transf_program cfg p = .ok tp) :
    (globalenv tp).toSenv = (globalenv p).toSenv := by
  have g := globalenv_preserved h
  have eq : (globalenv tp).symbols = (globalenv p).symbols := by
    funext id
    exact congrArg (PTree.get id) g.names
  simp [toSenv, eq, g.pub, funext g.volatile]

theorem init_mem_preserved {cfg : Config} {p : Mach.Program} {tp : Asm.Program}
    (h : transf_program cfg p = .ok tp) :
    init_mem cfg tp = init_mem cfg p := by
  have aux {l tl} (hl : ListForall2 (DefMatch cfg) l tl) (syms : Symbols) (m : Mem) :
      tl.foldlM (alloc_global cfg syms) m = l.foldlM (alloc_global cfg syms) m := by
    induction hl generalizing m with
    | nil => rfl
    | cons hd _ ih =>
      simp only [List.foldlM_cons]
      cases hd <;> simp only [alloc_global] <;> exact congrArg (fun k => _ >>= k) (funext ih)
  have hs : (globalenv tp).symbols = (globalenv p).symbols := by
    funext id
    exact congrArg (PTree.get id) (globalenv_preserved h).names
  rw [init_mem, init_mem, hs]
  exact aux (defs_match h) _ _

end LCC.ARM.Asmgen
