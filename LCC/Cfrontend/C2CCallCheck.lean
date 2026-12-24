/-
  The syntactic check of function bodies. Blocks and declarations have
  been removed and switches normalized when C2C sees the program, so the
  check asks for this. It does not look at the output of C2C.
-/
import LCC.Cfrontend.C2CCallFrame
import LCC.Cfrontend.C2CLocalCheck

namespace LCC.Cfrontend.C2CProof.Calls
open Cparser Cparser.CSemantics Ctypes Csyntax Direct
open Cparser.CSemantics.Calls hiding intTy

def armOk (S : Sigs) (ids : List C.ident) : C.stmt → Bool
  | .mk .Sskip _ | .mk .Sbreak _ => true
  | .mk (.Sdo a) _ => effectOk S ids a
  | .mk (.Sreturn (some a)) _ => expOk S ids a
  | .mk (.Sseq s t) _ => armOk S ids s && armOk S ids t
  | _ => false

def armsOk (S : Sigs) (ids : List C.ident) : C.stmt → Bool
  | .mk .Sskip _ => true
  | .mk (.Slabeled lbl s) _ => localLabel lbl && armOk S ids s
  | .mk (.Sseq (.mk (.Slabeled lbl s) _) t) _ =>
      localLabel lbl && armOk S ids s && armsOk S ids t
  | _ => false

def bodyOk (S : Sigs) (ids : List C.ident) : C.stmt → Bool
  | .mk .Sskip _ | .mk .Sbreak _ | .mk .Scontinue _ => true
  | .mk (.Sdo a) _ => effectOk S ids a
  | .mk (.Sreturn (some a)) _ => expOk S ids a
  | .mk (.Sseq s t) _ => bodyOk S ids s && bodyOk S ids t
  | .mk (.Sif a s t) _ => expOk S ids a && bodyOk S ids s && bodyOk S ids t
  | .mk (.Swhile a s) _ | .mk (.Sdowhile s a) _ => expOk S ids a && bodyOk S ids s
  | .mk (.Sfor i a j s) _ =>
      clauseOk S ids i && expOk S ids a && clauseOk S ids j && bodyOk S ids s
  | .mk (.Sswitch a s) _ => expOk S ids a && armsOk S ids s
  | _ => false

/-- One function, which may call those in S. A callee must be visible in
    the body and must not be a name which C2C expands. -/
def functionOk (S : Sigs) (f : C.fundef) : Bool :=
  header f && f.fd_params.all intParam && f.fd_locals.all slotOk &&
    decide ((frameIds f).map C.ident.name).Nodup &&
    decide ((frameIds f).map C.ident.stamp).Nodup &&
    bodyOk (callable S (frameIds f)) (frameIds f) f.fd_body

variable {Γ Φ : Scope} {S : Sigs} {ids : List C.ident} {s : C.stmt}

theorem armOk_sound (hid : ∀ id ∈ ids, ∃ i, (id, i) ∈ Γ) (hS : Covers S Φ)
    (h : armOk S ids s) : ∃ u ops, CallArm Γ Φ S s u ops := by
  fun_induction armOk S ids s
  · exact ⟨_, _, .skip _⟩
  · exact ⟨_, _, .stop _⟩
  · obtain ⟨x, hx⟩ := CallEffect.ofCheck hid hS h
    exact ⟨_, _, .effect _ hx⟩
  · obtain ⟨x, hx⟩ := (CallExpr.ofCheck hid hS).1 _ h
    exact ⟨_, _, .ret _ hx⟩
  · rename_i ih₁ ih₂
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, _, h₁⟩ := ih₁ h.1
    obtain ⟨_, _, h₂⟩ := ih₂ h.2
    exact ⟨_, _, .seq _ h₁ h₂⟩
  · contradiction

theorem armsOk_sound (hid : ∀ id ∈ ids, ∃ i, (id, i) ∈ Γ) (hS : Covers S Φ)
    (h : armsOk S ids s) : ∃ sl ops, CallSwitch Γ Φ S s sl ops := by
  fun_induction armsOk S ids s
  · exact ⟨_, _, .empty _⟩
  · simp only [Bool.and_eq_true] at h
    obtain ⟨_, _, hl⟩ := localLabel_sound h.1
    obtain ⟨_, _, hs⟩ := armOk_sound hid hS h.2
    exact ⟨_, _, .one _ hl hs⟩
  · rename_i ih
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, _, hl⟩ := localLabel_sound h.1.1
    obtain ⟨_, _, hs⟩ := armOk_sound hid hS h.1.2
    obtain ⟨_, _, ht⟩ := ih h.2
    exact ⟨_, _, .more _ _ hl hs ht⟩
  · contradiction

theorem clauseOk_sound (hid : ∀ id ∈ ids, ∃ i, (id, i) ∈ Γ) (hS : Covers S Φ)
    (h : clauseOk S ids s) : ∃ u, CallClause Γ Φ S s u := by
  unfold clauseOk at h
  split at h
  · exact ⟨_, .skip _⟩
  · obtain ⟨x, hx⟩ := CallEffect.ofCheck hid hS h
    exact ⟨_, .effect _ hx⟩
  · contradiction

theorem bodyOk_sound (hid : ∀ id ∈ ids, ∃ i, (id, i) ∈ Γ) (hS : Covers S Φ)
    (h : bodyOk S ids s) : ∃ u, CallStmt Γ Φ S s u := by
  have expr := (CallExpr.ofCheck hid hS).1
  fun_induction bodyOk S ids s
  · exact ⟨_, .skip _⟩
  · exact ⟨_, .stop _⟩
  · exact ⟨_, .cont _⟩
  · obtain ⟨x, hx⟩ := CallEffect.ofCheck hid hS h
    exact ⟨_, .effect _ hx⟩
  · obtain ⟨x, hx⟩ := expr _ h
    exact ⟨_, .ret _ hx⟩
  · rename_i ih₁ ih₂
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h₁⟩ := ih₁ h.1
    obtain ⟨_, h₂⟩ := ih₂ h.2
    exact ⟨_, .seq _ h₁ h₂⟩
  · rename_i ih₁ ih₂
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, ha⟩ := expr _ h.1.1
    obtain ⟨_, h₁⟩ := ih₁ h.1.2
    obtain ⟨_, h₂⟩ := ih₂ h.2
    exact ⟨_, .branch _ ha h₁ h₂⟩
  · rename_i ih
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, ha⟩ := expr _ h.1
    obtain ⟨_, hs⟩ := ih h.2
    exact ⟨_, .whileLoop _ ha hs⟩
  · rename_i ih
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, ha⟩ := expr _ h.1
    obtain ⟨_, hs⟩ := ih h.2
    exact ⟨_, .doLoop _ ha hs⟩
  · rename_i ih
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, hi⟩ := clauseOk_sound hid hS h.1.1.1
    obtain ⟨_, ha⟩ := expr _ h.1.1.2
    obtain ⟨_, hj⟩ := clauseOk_sound hid hS h.1.2
    obtain ⟨_, hs⟩ := ih h.2
    exact ⟨_, .forLoop _ hi ha hj hs⟩
  · simp only [Bool.and_eq_true] at h
    obtain ⟨_, ha⟩ := expr _ h.1
    obtain ⟨_, _, hs⟩ := armsOk_sound hid hS h.2
    exact ⟨_, .switch _ ha hs⟩
  · contradiction

end LCC.Cfrontend.C2CProof.Calls
