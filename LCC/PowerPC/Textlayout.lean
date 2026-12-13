/- Word alignment and bounds of PowerPC text symbols. -/
import LCC.PowerPC.Textproof

namespace LCC.PowerPC.Text

def WholeWords (bytes : List Byte) : Prop :=
  ∃ n, bytes.length = 4 * (n + 1)

private theorem whole_return (code : List Int32) :
    WholeWords ((code ++ [Encoding.blr]).flatMap Encoding.bytes) := by
  refine ⟨code.length, ?_⟩
  induction code with
  | nil => rfl
  | cons i code ih =>
    rw [List.cons_append,List.flatMap_cons,List.length_append,ih,List.length_cons]
    have : (Encoding.bytes i).length = 4 := rfl
    omega

theorem whole_image (c : Config) (f : Cminor.Function) (image : Backend.Image c)
    (h : Backend.compile c f = some image) : WholeWords image.bytes := by
  unfold Backend.compile at h
  split at h
  · obtain ⟨bytes,hb,rfl⟩ := Option.map_eq_some_iff.mp h
    unfold Long.compile at hb
    split at hb
    next =>
      split at hb
      next =>
        split at hb
        next =>
          obtain ⟨op,_,rfl⟩ := Option.map_eq_some_iff.mp hb
          exact whole_return (Long.code c op)
        next => contradiction
      next => contradiction
    next => contradiction
  split at h
  · obtain ⟨bytes,hb,rfl⟩ := Option.map_eq_some_iff.mp h
    unfold Select.compile at hb
    split at hb
    next =>
      split at hb
      next =>
        split at hb
        next =>
          cases hb
          exact whole_return ((Select.lower c).map Select.encode)
        next => contradiction
      next => contradiction
    next => contradiction
  split at h
  · obtain ⟨bytes,hb,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨⟨k,d⟩,_,rfl⟩ := Option.map_eq_some_iff.mp hb
    exact whole_return ((Loads.lower d k).map Loads.encode)
  split at h
  · obtain ⟨bytes,hb,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨⟨k,d⟩,_,rfl⟩ := Option.map_eq_some_iff.mp hb
    exact whole_return ([Stores.lower d k,.Pmr].map Stores.encode)
  split at h
  · obtain ⟨bytes,hb,rfl⟩ := Option.map_eq_some_iff.mp h
    unfold Floating.compile at hb
    split at hb
    next =>
      obtain ⟨op,_,hi⟩ := Option.bind_eq_some_iff.mp hb
      split at hi
      next =>
        cases hi
        exact whole_return [Floating.encode ⟨op,1,1,2⟩]
      next => contradiction
    next => contradiction
  · obtain ⟨bytes,hb,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨code,_,rfl⟩ := Option.map_eq_some_iff.mp hb
    exact ⟨_,Encoding.emit_length code⟩

private theorem build_bounds (c : Config) (base : Nat) (ds : List Def) (sec : Section c)
    (id : Ident) (sym : Symbol) (halign : 4 ∣ base)
    (h : build c base ds = some sec) (hs : PTree.get id sec.symbols = some sym) :
    4 ∣ sym.start ∧ 4 ∣ sym.size ∧ 0 < sym.size ∧ base ≤ sym.start ∧
      sym.start + sym.size ≤ base + sec.bytes.length := by
  induction ds generalizing base sec with
  | nil => cases h; contradiction
  | cons d ds ih =>
    obtain ⟨x,gd⟩ := d
    cases gd with
    | Gvar => contradiction
    | Gfun fd =>
      cases fd with
      | External => exact ih base sec halign h hs
      | Internal f =>
        simp only [build,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
        obtain ⟨im,hf,tail,ht,rfl⟩ := h
        obtain ⟨n,hn⟩ := whole_image c f im hf
        simp only [List.length_append]
        by_cases he : id = x
        · subst id
          simp only [PTree.gss,Option.some.injEq] at hs
          subst sym
          dsimp only
          omega
        · simp only [PTree.gso _ _ _ _ he] at hs
          have htail := ih _ tail (by omega) ht hs
          omega

theorem symbol_bounds {c : Config} (p : Cminor.program) (sec : Section c)
    (id : Ident) (sym : Symbol) (hc : compile c p = some sec)
    (hs : PTree.get id sec.symbols = some sym) :
    4 ∣ sym.start ∧ 4 ∣ sym.size ∧ 0 < sym.size ∧
      sym.start + sym.size ≤ sec.bytes.length ∧ sec.bytes.length ≤ 2 ^ 32 := by
  unfold compile at hc
  split at hc
  next =>
    obtain ⟨s,hb,h⟩ := Option.bind_eq_some_iff.mp hc
    split at h
    next hlen =>
      cases h
      have hbounds := build_bounds c 0 p.prog_defs sec id sym (by decide) hb hs
      omega
    next => contradiction
  next => contradiction

private theorem build_disjoint (c : Config) (base : Nat) (ds : List Def) (sec : Section c)
    (i j : Ident) (a b : Symbol) (hne : i ≠ j) (halign : 4 ∣ base)
    (h : build c base ds = some sec) (hi : PTree.get i sec.symbols = some a)
    (hj : PTree.get j sec.symbols = some b) :
    a.start + a.size ≤ b.start ∨ b.start + b.size ≤ a.start := by
  induction ds generalizing base sec with
  | nil => cases h; contradiction
  | cons d ds ih =>
    obtain ⟨x,gd⟩ := d
    cases gd with
    | Gvar => contradiction
    | Gfun fd =>
      cases fd with
      | External => exact ih base sec halign h hi hj
      | Internal f =>
        simp only [build,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
        obtain ⟨im,hf,tail,ht,rfl⟩ := h
        obtain ⟨n,hn⟩ := whole_image c f im hf
        have hal : 4 ∣ base + im.bytes.length := by omega
        by_cases ix : i = x
        · subst x
          simp only [PTree.gss,Option.some.injEq] at hi
          simp only [PTree.gso _ _ _ _ (Ne.symm hne)] at hj
          subst a
          exact .inl (build_bounds c _ ds tail j b hal ht hj).2.2.2.1
        · simp only [PTree.gso _ _ _ _ ix] at hi
          by_cases jx : j = x
          · subst x
            simp only [PTree.gss,Option.some.injEq] at hj
            subst b
            exact .inr (build_bounds c _ ds tail i a hal ht hi).2.2.2.1
          · simp only [PTree.gso _ _ _ _ jx] at hj
            exact ih _ tail hal ht hi hj

theorem symbol_disjoint {c : Config} (p : Cminor.program) (sec : Section c)
    (i j : Ident) (a b : Symbol) (hne : i ≠ j) (hc : compile c p = some sec)
    (hi : PTree.get i sec.symbols = some a) (hj : PTree.get j sec.symbols = some b) :
    a.start + a.size ≤ b.start ∨ b.start + b.size ≤ a.start := by
  unfold compile at hc
  split at hc
  next =>
    obtain ⟨s,hb,h⟩ := Option.bind_eq_some_iff.mp hc
    split at h
    next =>
      cases h
      exact build_disjoint c 0 p.prog_defs sec i j a b hne (by decide) hb hi hj
    next => contradiction
  next => contradiction

end LCC.PowerPC.Text
