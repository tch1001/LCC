/- Exact symbol resolution and execution of packed PowerPC leaf functions. -/
import LCC.PowerPC.Text

namespace LCC.PowerPC.Text

private theorem build_lookup (c : Config) (base : Nat) (ds : List Def) (sec : Section c)
    (prefixBytes : List Byte) (id : Ident) (image : Backend.Image c)
    (hn : (ds.map Prod.fst).Nodup) (hb : build c base ds = some sec)
    (hp : prefixBytes.length = base) :
    (PTree.get id sec.symbols).map (body c (prefixBytes ++ sec.bytes)) = some image ↔
    ∃ f, (id, Globdef.Gfun (.Internal f)) ∈ ds ∧ Backend.compile c f = some image := by
  induction ds generalizing base sec prefixBytes with
  | nil =>
    cases hb
    simp
  | cons d ds ih =>
    simp only [List.map_cons,List.nodup_cons] at hn
    obtain ⟨x,gd⟩ := d
    cases gd with
    | Gvar => contradiction
    | Gfun fd =>
      cases fd with
      | External ef =>
        simpa only [List.mem_cons, Prod.mk.injEq, Globdef.Gfun.injEq, reduceCtorEq,
          and_false, false_or] using ih base sec prefixBytes hn.2 hb hp
      | Internal f =>
        simp only [build,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hb
        obtain ⟨im,hf,tail,ht,rfl⟩ := hb
        by_cases h : id = x
        · subst id
          have hnone (g : Cminor.Function) :
              (x, Globdef.Gfun (.Internal g)) ∉ ds := by
            intro hm
            exact hn.1 (List.mem_map.mpr ⟨_,hm,rfl⟩)
          simp only [PTree.gss,Option.map_some,Option.some.injEq,List.mem_cons,hnone,
            or_false, Prod.mk.injEq, Globdef.Gfun.injEq, Fundef.Internal.injEq,
            true_and, exists_eq_left,hf]
          subst base
          simp [body]
        · have hi := ih (base + im.bytes.length) tail (prefixBytes ++ im.bytes) hn.2 ht
            (by simp [hp])
          simpa only [PTree.gso _ _ _ _ h, List.append_assoc, List.mem_cons, Prod.mk.injEq,
            h,false_and,false_or] using hi

private theorem resolve_iff (p : Cminor.program) (id : Ident) (f : Cminor.Function)
    (hn : (prog_defs_names p).Nodup) :
    resolve p id = some f ↔ (id, Globdef.Gfun (.Internal f)) ∈ p.prog_defs := by
  have hg : PTree.get id (prog_defmap p) = some (.Gfun (.Internal f)) ↔
      (id, Globdef.Gfun (.Internal f)) ∈ p.prog_defs :=
    ⟨in_prog_defmap,prog_defmap_norepet p id _ hn⟩
  rw [← hg, Genv.find_def_symbol]
  simp only [resolve, bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨b,hs,fd,hf,h⟩
    split at h
    next =>
      cases h
      exact ⟨b,hs,Genv.find_funct_ptr_iff.mp hf⟩
    next => contradiction
  · rintro ⟨b,hs,hf⟩
    exact ⟨b,hs,_,Genv.find_funct_ptr_iff.mpr hf,rfl⟩

theorem lookup_iff (c : Config) (p : Cminor.program) (sec : Section c)
    (id : Ident) (image : Backend.Image c) (hc : compile c p = some sec) :
    lookup sec id = some image ↔ ∃ f, resolve p id = some f ∧ Backend.compile c f = some image := by
  unfold compile at hc
  split at hc
  next hn =>
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp hc
    split at h
    next =>
      cases h
      simp only [resolve_iff p id _ hn]
      exact build_lookup c 0 p.prog_defs _ [] id image hn hs rfl
    next => contradiction
  next => contradiction

private theorem build_all (c : Config) (base : Nat) (ds : List Def) (sec : Section c)
    (hb : build c base ds = some sec) (id : Ident) (f : Cminor.Function)
    (hf : (id, Globdef.Gfun (.Internal f)) ∈ ds) :
    ∃ image, Backend.compile c f = some image := by
  induction ds generalizing base sec with
  | nil => contradiction
  | cons d ds ih =>
    obtain ⟨x,gd⟩ := d
    cases gd with
    | Gvar => contradiction
    | Gfun fd =>
      cases fd with
      | External =>
        apply ih base sec hb
        exact (List.mem_cons.mp hf).resolve_left (by intro e; cases e)
      | Internal =>
        simp only [build,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hb
        obtain ⟨im,h,tail,ht,rfl⟩ := hb
        rcases List.mem_cons.mp hf with he | hmem
        · cases he
          exact ⟨im,h⟩
        · exact ih _ tail ht hmem

/-- No internally defined function is silently dropped during packing. -/
theorem complete (c : Config) (p : Cminor.program) (sec : Section c)
    (id : Ident) (f : Cminor.Function) (hc : compile c p = some sec)
    (hf : resolve p id = some f) :
    ∃ image, lookup sec id = some image ∧ Backend.compile c f = some image := by
  have hlookup := lookup_iff c p sec id
  have hall (image) := (hlookup image hc).mpr
  unfold compile at hc
  split at hc
  next hn =>
    obtain ⟨s,hs,_⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨image,hi⟩ := build_all c 0 p.prog_defs s hs id f ((resolve_iff p id f hn).mp hf)
    exact ⟨image,hall image ⟨f,hf,hi⟩,hi⟩
  next => contradiction

theorem invoke_correct {c : Config} (p : Cminor.program) (sec : Section c) (id : Ident)
    (e : Backend.Entry c) (m : Target.Memory c.target) (k : Cminor.Cont)
    (eff : Target.Cminor.Effects) (v : Val) (after : Target.Memory c.target)
    (hc : compile c p = some sec) (hr : invoke sec id e m = some (v,after)) :
    ∃ f image final, resolve p id = some f ∧ lookup sec id = some image ∧
      Stores.SameCaller m.raw final after.raw ∧
      Leaf.steps c.target eff (Genv.globalenv p)
        (.Callstate (.Internal f) (Backend.args e image.mode) k m.raw)
        E0 (.Returnstate v (Cminor.call_cont k) final) := by
  obtain ⟨image,hi,hb⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨f,hf,hcode⟩ := (lookup_iff c p sec id image hc).mp hi
  obtain ⟨final,hm,hs⟩ := Backend.compile_correct eff (Genv.globalenv p) f image e m k v after hcode hb
  exact ⟨f,image,final,hf,hi,hm,hs⟩

end LCC.PowerPC.Text
