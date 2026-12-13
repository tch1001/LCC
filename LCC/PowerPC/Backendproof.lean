/- End-to-end leaf theorem for the unified PowerPC compiler. -/
import LCC.PowerPC.Backend

namespace LCC.PowerPC.Backend

variable {c : Config}

private theorem accepted {image : Image c} {e : Entry c} {m after : Target.Memory c.target}
    {v : Val} (h : run image e m = some (v,after)) : accepts e image.mode = true := by
  unfold run at h
  split at h
  next => assumption
  next => contradiction

private theorem pointer_arg (e : Entry c) (h : (!(e.numeric 3)) = true) :
    ∃ b d, e.values 3 = .ptr b d := by
  cases he : e.gpr 3 with
  | raw => simp only [Entry.numeric, he, Bool.not_true, Bool.false_eq_true] at h
  | ptr b d => exact ⟨b,d,by simp only [Entry.values, he]⟩

private theorem word_arg (e : Entry c) (h : e.numeric 4 = true) :
    ∃ n, e.values 4 = .int n := by
  cases he : e.gpr 4 with
  | raw n => exact ⟨I64.loword n,by simp only [Entry.values, he]⟩
  | ptr => simp only [Entry.numeric, he, Bool.false_eq_true] at h

/-- For every accepted leaf and every successful execution, construct a
    target Cminor call with the ABI input values and the identical return
    value. All caller-visible blocks retain exactly the byte contents and
    permissions of the post-execution machine memory. This covers writes,
    reads, scalar arithmetic and selection under the same statement. -/
theorem compile_correct (eff : Target.Cminor.Effects) (ge : Cminor.genv)
    (f : Cminor.Function) (image : Image c) (e : Entry c) (m : Target.Memory c.target)
    (k : Cminor.Cont) (v : Val) (after : Target.Memory c.target)
    (hc : compile c f = some image) (hr : run image e m = some (v, after)) :
    ∃ final, Stores.SameCaller m.raw final after.raw ∧
      Leaf.steps c.target eff ge (.Callstate (.Internal f) (args e image.mode) k m.raw)
        E0 (.Returnstate v (Cminor.call_cont k) final) := by
  have ha := accepted hr
  unfold compile at hc
  split at hc
  · obtain ⟨bytes,h,rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨rs,hb,hs⟩ := Long.compile_target c eff ge m.raw f bytes h k e.raw e.carry
    simp only [run, ha, ↓reduceIte, hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl,rfl⟩ := hr
    exact hs
  split at hc
  · obtain ⟨bytes,h,rfl⟩ := Option.map_eq_some_iff.mp hc
    have hbool : e.words 3 = I32.zero ∨ e.words 3 = I32.one :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp ha).2
    obtain ⟨rs,hb,hs⟩ := Select.compile_target c eff ge m.raw f bytes h k e.words e.equal hbool
    simp only [run, ha, ↓reduceIte, hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl,rfl⟩ := hr
    exact hs
  split at hc
  · obtain ⟨bytes,h,rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨block,d,hp⟩ := pointer_arg e ha
    obtain ⟨_,_,_,_,hs⟩ := Loads.compile_target c eff ge m f bytes k e.values block d h hp
    simp only [run, ha, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at hr
    obtain ⟨rs,hb,rfl,rfl⟩ := hr
    exact (hs rs hb).2
  split at hc
  · obtain ⟨bytes,h,rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨block,d,hp⟩ := pointer_arg e (Bool.and_eq_true_iff.mp ha).1
    obtain ⟨n,hv⟩ := word_arg e (Bool.and_eq_true_iff.mp ha).2
    obtain ⟨_,_,_,_,hs⟩ := Stores.compile_target c eff ge m f bytes k e.values block d n h hp hv
    simp only [run, ha, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at hr
    obtain ⟨⟨rs,m'⟩,hb,rfl,rfl⟩ := hr
    exact (hs _ _ hb).2
  split at hc
  · obtain ⟨bytes,h,rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨rs,hb,_,hs⟩ := Floating.compile_target c eff ge m.raw f bytes h k e.fpr ha
    simp only [run, ha, ↓reduceIte, hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl,rfl⟩ := hr
    exact hs
  · obtain ⟨bytes,h,rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨_,rs,hb,_,hs⟩ := Encoding.compileBytes_target c eff ge m.raw f k e.words bytes h
    simp only [run, ha, ↓reduceIte, hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl,rfl⟩ := hr
    exact hs

end LCC.PowerPC.Backend
