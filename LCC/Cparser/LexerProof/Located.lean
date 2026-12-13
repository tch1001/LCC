/- The located scanner is a refinement of the lightweight successful path. -/
import LCC.Cparser.LexerProof.Fuel

namespace LCC.Cparser.Lexer
namespace Proof

def project {α β : Type} (f : α → β) (x : Except ScanError (α × St)) : Option (β × St) :=
  x.toOption.map fun p => (f p.1, p.2)

def eraseScan (r : LocatedScan) : PreToken × Text × Bool :=
  (r.token, r.rest, r.lineBegin)

theorem map_bind {α β γ : Type} (x : M α) (f : α → β) (k : β → M γ) :
    (x.map f >>= k) = (x >>= fun a => k (f a)) := by
  change ((f <$> x) >>= k) = _
  rw [map_eq_pure_bind, bind_assoc]
  simp only [pure_bind]

theorem next_project (cfg bound fuel b input skipped s) :
    project eraseScan (nextTokenLocatedWithLength cfg bound fuel b input skipped s) =
      (nextTokenWithBound cfg bound fuel b input s).toOption := by
  induction fuel generalizing b input skipped s with
  | zero => rw [nextTokenWithBound, nextTokenLocatedWithLength]; rfl
  | succ fuel ih =>
    rw [nextTokenWithBound, nextTokenLocatedWithLength]
    split
    · unfold initialLinebeginWithFuel skipLineBegin
      rw [bind_assoc, map_bind]
      cases hs : skipLineBeginWithLength 0 input s with
      | error _ => rw [bind_error _ hs, bind_error _ hs]; rfl
      | ok p =>
        rcases p with ⟨⟨trimmed, w⟩, sm⟩
        rw [bind_success _ hs, bind_success _ hs]
        dsimp only
        split
        · rename_i after
          unfold hash
          rw [bind_get, bind_assoc, bind_assoc]
          cases hh : hashWithLength after sm with
          | error _ => rw [bind_error _ hh, bind_error _ hh]; rfl
          | ok v =>
            rcases v with ⟨⟨tok, rest, n⟩, sh⟩
            rw [bind_success _ hh, bind_success _ hh]
            cases tok with
            | none => exact ih _ _ _ _
            | some => rfl
        · rw [bind_get, map_bind]
          cases hi : initialWithFuel cfg bound trimmed sm with
          | error _ => rw [bind_error _ hi, bind_error _ hi]; rfl
          | ok v =>
            rcases v with ⟨⟨step, n⟩, si⟩
            rw [bind_success _ hi, bind_success _ hi]
            cases step with
            | emit => rfl
            | skip => exact ih _ _ _ _
    · rw [bind_get, map_bind]
      cases hi : initialWithFuel cfg bound input s with
      | error _ => rw [bind_error _ hi, bind_error _ hi]; rfl
      | ok v =>
        rcases v with ⟨⟨step, n⟩, si⟩
        rw [bind_success _ hi, bind_success _ hi]
        cases step with
        | emit => rfl
        | skip => exact ih _ _ _ _

def eraseTokens : List LocatedPreToken → List PreToken := List.map LocatedPreToken.token

theorem loop_project (cfg bound fuel b input acc offset bol s) :
    project eraseTokens (tokenizeLocatedLoopFrom cfg bound fuel b input acc offset bol s) =
      (tokenizeLoopWithBound cfg bound fuel b input (eraseTokens acc) s).toOption := by
  induction fuel generalizing b input acc offset bol s with
  | zero => rw [tokenizeLoopWithBound, tokenizeLocatedLoopFrom]; rfl
  | succ fuel ih =>
    rw [tokenizeLoopWithBound, tokenizeLocatedLoopFrom]
    have hp := next_project cfg bound bound b input 0 s
    cases hs : nextTokenLocatedWithLength cfg bound bound b input 0 s with
    | error _ =>
      rw [hs] at hp
      cases hn : nextTokenWithBound cfg bound bound b input s with
      | error _ => rw [bind_error _ hs, bind_error _ hn]; rfl
      | ok _ => rw [hn] at hp; cases hp
    | ok v =>
      rcases v with ⟨r, sm⟩
      rw [hs] at hp
      cases hn : nextTokenWithBound cfg bound bound b input s with
      | error _ => rw [hn] at hp; cases hp
      | ok y =>
        rw [hn] at hp
        change some (eraseScan r, sm) = some y at hp
        cases hp
        rw [bind_success _ hs, bind_success _ hn, bind_get]
        rcases r with ⟨t, rest, lb, start, pos, skip, n⟩
        dsimp only [eraseScan]
        split
        · simp [project, pure_apply, eraseTokens, Except.toOption]
        · exact ih _ _ _ _ _ _

end Proof

open Proof in
theorem runLocated_project (cfg : Config) (filename text : String) :
    ((runLocated cfg filename text).toOption.map (fun p => (eraseTokens p.1, p.2))) =
      (run cfg filename text).toOption := by
  unfold runLocated run tokenizeLocatedLoop
  dsimp only [StateT.run]
  let cs := text.toList
  let bound := cs.length + 1
  let s : St := ⟨filename, 1, []⟩
  generalize hoff : text.toUTF8.toList.length - utf8ByteLengthList text.toList = off
  generalize hbol : beginningOfLineAt text.toUTF8.toList off = bol
  have hp := loop_project cfg bound bound true cs [] off bol s
  change project eraseTokens _ = (tokenizeLoopWithBound cfg bound bound true cs [] s).toOption at hp
  cases hl : tokenizeLocatedLoopFrom cfg bound bound true cs [] off bol s <;>
    cases hr : tokenizeLoopWithBound cfg bound bound true cs [] s <;>
    rw [hl, hr] at hp <;> cases hp <;> rfl

end LCC.Cparser.Lexer
