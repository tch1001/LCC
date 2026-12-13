/- Input length plus one is a sufficient budget at every recursive call.
   Increasing these bounds leaves successes, errors and warnings unchanged. -/
import LCC.Cparser.LexerProof.Stream

namespace LCC.Cparser.Lexer
namespace Proof

theorem bind_error {α β : Type} {x : M α} {s e} (f : α → M β)
    (h : x s = .error e) : (x >>= f) s = .error e := by
  change Except.bind (x s) _ = _
  rw [h]; rfl

theorem bind_success {α β : Type} {x : M α} {s a s'} (f : α → M β)
    (h : x s = .ok (a, s')) : (x >>= f) s = f a s' := by
  change Except.bind (x s) _ = _
  rw [h]; rfl

theorem literal_stable {cs : Text} {f g : Nat} (hf : cs.length < f) (hg : cs.length < g)
    (cfg e q missing exhausted acc off) :
    literalWithLength cfg e q missing exhausted f cs acc off =
    literalWithLength cfg e q missing exhausted g cs acc off := by
  induction f generalizing g cs acc off with
  | zero => omega
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      rw [literalWithLength.eq_def, literalWithLength.eq_def]
      dsimp only
      split <;> try rfl
      split <;> try rfl
      rename_i c tail _ _
      funext s
      cases hc : charWithLength (c :: tail) s with
      | error _ => rw [bind_error _ hc, bind_error _ hc]
      | ok p =>
        rcases p with ⟨⟨x, rest, w⟩, sm⟩
        obtain ⟨_, d, ds, he, _, _⟩ := character_sound hc
        rw [he, List.length_append] at hf hg
        simp only [List.length_cons] at hf hg
        rw [bind_success _ hc, bind_success _ hc]
        exact congrFun (ih (cs := rest) (g := g) (by omega) (by omega) _ _) _

theorem initial_stable {cs : Text} {f g : Nat} (hf : cs.length < f) (hg : cs.length < g)
    (cfg : Config) : initialWithFuel cfg f cs = initialWithFuel cfg g cs := by
  funext s
  unfold initialWithFuel
  rw [bind_get, bind_get]
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  all_goals
    rename_i rest ho
    obtain ⟨opener, he, _, _⟩ := opening_sound ho
    rw [he, List.length_append] at hf hg
    rw [literal_stable (cs := rest) (f := f) (g := g) (by omega) (by omega)]

theorem linebegin_stable {cs : Text} {f g : Nat} (hf : cs.length < f) (hg : cs.length < g)
    (cfg : Config) : initialLinebeginWithFuel cfg f cs = initialLinebeginWithFuel cfg g cs := by
  funext s
  unfold initialLinebeginWithFuel
  cases hs : skipLineBegin cs s with
  | error _ => rw [bind_error _ hs, bind_error _ hs]
  | ok p =>
    rcases p with ⟨trimmed, sm⟩
    rw [bind_success _ hs, bind_success _ hs]
    unfold skipLineBegin at hs
    obtain ⟨⟨ys, n⟩, ht, he⟩ := map_ok hs
    change ys = trimmed at he; subst ys
    obtain ⟨_, _, ws, rfl, _⟩ := trim_sound (cfg := cfg) ht
    rw [List.length_append] at hf hg
    have hi := initial_stable (cs := trimmed) (f := f) (g := g) (by omega) (by omega) cfg
    split <;> simp [hi]

def scan (cfg : Config) (bound : Nat) (b : Bool) (cs : Text) : M Step :=
  if b then initialLinebeginWithFuel cfg bound cs else (initialWithFuel cfg bound cs).map (·.1)

theorem scan_stable {cs : Text} {f g : Nat} (hf : cs.length < f) (hg : cs.length < g)
    (cfg b) : scan cfg f b cs = scan cfg g b cs := by
  unfold scan
  rw [initial_stable hf hg, linebegin_stable hf hg]

theorem match_shrinks {cfg b l cs rest lb n l'}
    (h : Match cfg b l cs (.skip rest lb) n l') : rest.length < cs.length := by
  cases h with
  | skip he _ hlex =>
    have := List.length_pos_iff.mpr hlex.nonempty
    rw [he, List.length_append]; omega

theorem scan_shrinks {cfg bound b cs s s' rest lb}
    (h : scan cfg bound b cs s = .ok (.skip rest lb, s')) : rest.length < cs.length := by
  unfold scan at h
  split at h
  · unfold initialLinebeginWithFuel at h
    obtain ⟨trimmed, sm, hs, hh⟩ := bind_ok h
    unfold skipLineBegin at hs
    obtain ⟨⟨ys, n⟩, ht, he⟩ := map_ok hs
    change ys = trimmed at he; subst ys
    obtain ⟨hr, _, ws, rfl, _⟩ := trim_sound (cfg := cfg) ht
    split at hh
    · obtain ⟨⟨tok, after⟩, sh, hhash, hp⟩ := bind_ok hh
      unfold hash at hhash
      obtain ⟨⟨token, tail, w⟩, mid, hd, he⟩ := bind_ok hhash
      cases he
      obtain ⟨line, rfl, _⟩ := hash_sound hd
      cases tok <;> cases hp
      simp; omega
    · obtain ⟨⟨st, w⟩, hi, he⟩ := map_ok hh
      cases he
      have := match_shrinks (initial_sound hr hi)
      rw [List.length_append]; omega
  · obtain ⟨⟨st, w⟩, hi, he⟩ := map_ok h
    cases he
    exact match_shrinks (initial_sound (b := false) (by simp [Ready]) hi)

theorem next_unfold (cfg bound f b cs) :
    nextTokenWithBound cfg bound (f + 1) b cs = (do
      match ← scan cfg bound b cs with
      | .emit t rest lb => pure (t, rest, lb)
      | .skip rest lb => nextTokenWithBound cfg bound f lb rest) := by
  rw [nextTokenWithBound]
  cases b <;> rfl

theorem next_stable {cs : Text} {bound bound' f g : Nat}
    (hb : cs.length < bound) (hb' : cs.length < bound')
    (hf : cs.length < f) (hg : cs.length < g) (cfg b) :
    nextTokenWithBound cfg bound f b cs = nextTokenWithBound cfg bound' g b cs := by
  induction f generalizing g b cs with
  | zero => omega
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      rw [next_unfold, next_unfold, scan_stable hb hb']
      funext s
      cases hs : scan cfg bound' b cs s with
      | error _ => rw [bind_error _ hs, bind_error _ hs]
      | ok p =>
        rcases p with ⟨step, sm⟩
        rw [bind_success _ hs, bind_success _ hs]
        cases step with
        | emit => rfl
        | skip rest lb =>
          have := scan_shrinks hs
          exact congrFun (ih (cs := rest) (g := g) (by omega) (by omega) (by omega) (by omega) lb) _

theorem loop_stable {cs : Text} {bound bound' f g : Nat}
    (hb : cs.length < bound) (hb' : cs.length < bound')
    (hf : cs.length < f) (hg : cs.length < g) (cfg b acc) :
    tokenizeLoopWithBound cfg bound f b cs acc = tokenizeLoopWithBound cfg bound' g b cs acc := by
  induction f generalizing g b cs acc with
  | zero => omega
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      rw [tokenizeLoopWithBound, tokenizeLoopWithBound, next_stable hb hb' hb hb']
      funext s
      cases hs : nextTokenWithBound cfg bound' bound' b cs s with
      | error _ => rw [bind_error _ hs, bind_error _ hs]
      | ok p =>
        rcases p with ⟨⟨t, rest, lb⟩, sm⟩
        rw [bind_success _ hs, bind_success _ hs]
        dsimp only
        split
        · rfl
        · rename_i hne
          rcases (next_sound hs).end_or_consumes with ⟨he, _⟩ | ⟨_, chars, hn, rfl⟩
          · exact False.elim (hne he)
          have := List.length_pos_iff.mpr hn
          rw [List.length_append] at hb hb' hf hg
          exact congrFun (ih (cs := rest) (g := g) (by omega) (by omega) (by omega) (by omega) lb _) _

end Proof

/-- Changing the public lexer's bound to any larger value has no effect,
    including on failures, diagnostics and the warning list. -/
theorem run_bound (cfg : Config) (filename text : String) {n : Nat} (hn : text.toList.length < n) :
    run cfg filename text =
      match (tokenizeLoopWithBound cfg n n true text.toList []).run ⟨filename, 1, []⟩ with
      | .ok (ts, st) => .ok (ts, st.warnings.reverse)
      | .error failure => .error failure.error := by
  unfold run
  dsimp only
  rw [Proof.loop_stable (Nat.lt_succ_self _) hn (Nat.lt_succ_self _) hn]
  rfl

end LCC.Cparser.Lexer
