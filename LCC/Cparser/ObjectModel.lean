/-
  Models of external functions that only read memory. Such a function is a
  tree of decisions over the bytes at its pointer arguments. It cannot see
  addresses, so related memories give related results, and it satisfies the
  laws that CompCert asks of the semantics of external calls.
-/
import LCC.Cparser.ObjectLinkProof
import LCC.Cparser.ObjectLocalRun
import LCC.Cparser.ObjectMoves

namespace LCC.Cparser.CSemantics.Objects
open Mem (Agree)

/-! ## Trees -/

/-- What a function sees of an argument. An indeterminate value is an error. -/
inductive Arg where
  | int (n : Int32)
  | long (n : Int64)
  | float (x : Float)
  | single (x : Float32')
  | pointer

def Arg.of : Val → Option Arg
  | .Vint n => some (.int n)
  | .Vlong n => some (.long n)
  | .Vfloat x => some (.float x)
  | .Vsingle x => some (.single x)
  | .Vptr .. => some .pointer
  | .Vundef => none

/-- Read some bytes, each at an offset from a pointer argument, then answer. -/
inductive Reader (α : Type) where
  | done (a : α)
  | fail
  | read (i : Nat) (o : Int) (k : Byte → Reader α)

namespace Reader
variable {α β : Type}

def bind : Reader α → (α → Reader β) → Reader β
  | .done a, f => f a
  | .fail, _ => .fail
  | .read i o k, f => .read i o fun x => (k x).bind f

instance : Monad Reader where
  pure := .done
  bind := .bind

/-- One byte at a pointer argument. -/
def byte (vs : List Val) (m : Mem) (i : Nat) (o : Int) : Option (Byte × Access) :=
  match vs[i]? with
  | some (.Vptr b p) =>
      let q := POfs.unsigned (POfs.add p (POfs.repr o))
      match Mem.loadbytes m b q 1 with
      | some [.Byte x] => some (x, .bytes .read b q (q + 1))
      | _ => none
  | _ => none

theorem byte_iff {vs : List Val} {m : Mem} {i : Nat} {o : Int} {x : Byte} {a : Access} :
    byte vs m i o = some (x, a) ↔ ∃ b p, vs[i]? = some (.Vptr b p) ∧
      Mem.loadbytes m b (POfs.unsigned (POfs.add p (POfs.repr o))) 1 = some [.Byte x] ∧
      a = .bytes .read b (POfs.unsigned (POfs.add p (POfs.repr o)))
        (POfs.unsigned (POfs.add p (POfs.repr o)) + 1) := by
  constructor
  · intro h
    unfold byte at h
    split at h
    · rename_i b p hv
      dsimp only at h
      split at h
      · rename_i hl; cases h; exact ⟨b, p, hv, hl, rfl⟩
      · contradiction
    · contradiction
  · rintro ⟨b, p, hv, hl, rfl⟩
    unfold byte
    rw [hv]; dsimp only; rw [hl]

def run (vs : List Val) (m : Mem) : Reader α → Option (α × Log)
  | .done a => some (a, [])
  | .fail => none
  | .read i o k => do
      let (x, a) ← byte vs m i o
      let (r, X) ← (k x).run vs m
      return (r, a :: X)

end Reader

/-- A result, and a line for the outside. -/
structure Answer where
  value : Val
  output : Option (String × List Eventval) := none

/-- External functions by name, signature and arguments. -/
abbrev Library := String → Signature → List Arg → Reader Answer

/-- The results of these functions are numbers in the range of their type. -/
def numeric : Val → Xtype → Bool
  | .Vint n, .Xbool => n == I32.zero || n == I32.one
  | .Vint n, .Xint8signed => n == I32.sign_ext 8 n
  | .Vint n, .Xint8unsigned => n == I32.zero_ext 8 n
  | .Vint n, .Xint16signed => n == I32.sign_ext 16 n
  | .Vint n, .Xint16unsigned => n == I32.zero_ext 16 n
  | .Vint _, .Xint | .Vlong _, .Xlong | .Vfloat _, .Xfloat | .Vsingle _, .Xsingle
  | .Vundef, .Xvoid => true
  | _, _ => false

def Answer.log (a : Answer) : Log := (a.output.map fun e => .event (.Event_annot e.1 e.2)).toList

def Library.model (L : Library) : Model := fun name sg vs m => do
  let as ← vs.mapM Arg.of
  let (a, X) ← (L name sg as).run vs m
  guard (numeric a.value sg.sig_res)
  return (a.value, m, X ++ a.log)

variable {L : Library} {name : String} {sg : Signature}

theorem Library.model_iff {vs : List Val} {m m' : Mem} {v : Val} {X : Log} :
    L.model name sg vs m = some (v, m', X) ↔ ∃ as a Y, vs.mapM Arg.of = some as ∧
      (L name sg as).run vs m = some (a, Y) ∧ numeric a.value sg.sig_res = true ∧
      v = a.value ∧ m' = m ∧ X = Y ++ a.log := by
  unfold Library.model
  constructor
  · intro h
    obtain ⟨as, has, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨a, Y⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u, hg, h⟩ := Option.bind_eq_some_iff.mp h
    by_cases hn : numeric a.value sg.sig_res = true
    · cases h; exact ⟨as, a, Y, has, hr, hn, rfl, rfl, rfl⟩
    · rw [guard, if_neg hn] at hg; contradiction
  · rintro ⟨as, a, Y, has, hr, hn, rfl, rfl, rfl⟩
    simp only [has, hr, hn, Option.bind_eq_bind, Option.bind_some, guard, if_true]
    rfl

theorem numeric_inject {f : Val.Meminj} {v : Val} {t : Xtype} (h : numeric v t = true) :
    Val.inject f v v := by
  cases v <;> first | (constructor; done) | (cases t <;> contradiction)

theorem numeric_type : ∀ {v : Val} {t : Xtype}, numeric v t = true → Val.has_rettype v t := by
  intro v t
  cases v with
  | Vint n => cases t with
    | Xbool =>
      intro h
      rcases (Bool.or_eq_true (n == I32.zero) (n == I32.one)).mp h with h | h
      · exact .inl (eq_of_beq h)
      · exact .inr (eq_of_beq h)
    | Xint8signed => exact fun h => eq_of_beq (a := n) (b := I32.sign_ext 8 n) h
    | Xint8unsigned => exact fun h => eq_of_beq (a := n) (b := I32.zero_ext 8 n) h
    | Xint16signed => exact fun h => eq_of_beq (a := n) (b := I32.sign_ext 16 n) h
    | Xint16unsigned => exact fun h => eq_of_beq (a := n) (b := I32.zero_ext 16 n) h
    | Xint => exact fun _ => trivial
    | _ => exact fun h => absurd h Bool.false_ne_true
  | _ => cases t <;> intro h <;> first | contradiction | trivial

/-! ## Related memories -/

theorem loadbytes_byte {f : Val.Meminj} {m' : Mem} {b' : Block} {o' : Int} {x : Byte}
    (h : ∃ ys, Mem.loadbytes m' b' o' 1 = some ys ∧ ListForall2 (memval_inject f) [.Byte x] ys) :
    Mem.loadbytes m' b' o' 1 = some [.Byte x] := by
  obtain ⟨ys, h, hy⟩ := h
  cases hy with
  | cons hx hn => cases hn; cases hx; exact h

theorem args_inject {f : Val.Meminj} : ∀ {vs vs' : List Val} {as : List Arg}, vs.mapM Arg.of = some as →
    ListForall2 (Val.inject f) vs vs' → vs'.mapM Arg.of = some as
  | [], _, _, h, .nil => h
  | v :: vs, _, _, h, .cons (b1 := v') hv hvs => by
      simp only [List.mapM_cons] at h ⊢
      obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨as, has, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      have : Arg.of v' = some a := by cases hv <;> first | exact ha | contradiction
      rw [this, args_inject has hvs]; rfl

theorem forall2_get {f : Val.Meminj} : ∀ {vs vs' : List Val}, ListForall2 (Val.inject f) vs vs' →
    ∀ {i : Nat} {v}, vs[i]? = some v → ∃ v', vs'[i]? = some v' ∧ Val.inject f v v'
  | _, _, .nil, i, v, h => by simp at h
  | _, _, .cons hv _, 0, v, h => by cases h; exact ⟨_, rfl, hv⟩
  | _, _, .cons _ hvs, i+1, v, h => by
      simp only [List.getElem?_cons_succ] at h ⊢
      exact forall2_get hvs h

/-- One byte in an injected memory. -/
theorem Reader.byte_inject {f : Val.Meminj} {m m' : Mem} (hm : Mem.inject f m m') {vs vs' : List Val}
    (hvs : ListForall2 (Val.inject f) vs vs') {i : Nat} {o : Int} {x : Byte} {a : Access}
    (h : Reader.byte vs m i o = some (x, a)) :
    ∃ b b' q d, a = .bytes .read b q (q + 1) ∧ f b = some (b', d) ∧
      Reader.byte vs' m' i o = some (x, .bytes .read b' (q + d) (q + d + 1)) := by
  obtain ⟨b, p, hv, hl, rfl⟩ := byte_iff.mp h
  obtain ⟨v', hv', hi⟩ := forall2_get hvs hv
  cases hi with
  | inject_ptr _ _ b' p' d hf hp =>
    have hr := Mem.loadbytes_range_perm _ _ _ _ _ hl
    have ha : POfs.unsigned (POfs.add p' (POfs.repr o)) =
        POfs.unsigned (POfs.add p (POfs.repr o)) + d := by
      rw [hp, POfs.add_assoc, POfs.add_commut (POfs.repr d), ← POfs.add_assoc]
      exact Mem.address_inject hm (hr _ (by omega)) hf
    refine ⟨b, b', _, d, rfl, hf, byte_iff.mpr ⟨b', p', hv', ?_, by rw [ha]⟩⟩
    rw [ha]
    exact loadbytes_byte (Mem.loadbytes_inject hm hl hf)

theorem Reader.run_rel {α : Type} {w : World} {vs vs' : List Val} (hvs : ListRel w vs vs') :
    ∀ (r : Reader α) {a : α} {X : Log}, r.run vs w.left = some (a, X) →
      ∃ X', r.run vs' w.right = some (a, X') ∧ LogRel w X X'
  | .done _, _, _, h => by cases h; exact ⟨[], rfl, .nil⟩
  | .fail, _, _, h => by cases h
  | .read i o k, a, X, h => by
      simp only [Reader.run] at h ⊢
      obtain ⟨⟨x, c⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨r, Y⟩, h₂, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨b, b', q, d, rfl, hf, h₁'⟩ := byte_inject w.inj hvs h₁
      cases w.ren.delta hf
      obtain ⟨Y', h₂', hY⟩ := run_rel hvs (k x) h₂
      rw [h₁']
      simp only [Option.bind_eq_bind, Option.bind_some, h₂']
      refine ⟨_, rfl, .cons ?_ hY⟩
      rw [Int.add_zero]
      exact .bytes hf

theorem LogRel.answer {w : World} (a : Answer) : LogRel w a.log a.log := by
  unfold Answer.log
  cases a.output with
  | none => exact .nil
  | some e => exact .cons .event .nil

/-- A library treats related memories alike. -/
theorem Library.natural (L : Library) : L.model.Natural := by
  rintro name sg w vs vs' hvs ⟨v, m, Z⟩ h
  obtain ⟨as, a, X, has, hr, hn, rfl, rfl, rfl⟩ := Library.model_iff.mp h
  obtain ⟨X', hr', hX⟩ := Reader.run_rel hvs _ hr
  exact ⟨(a.value, w.right, X' ++ a.log),
    Library.model_iff.mpr ⟨as, a, X', args_inject has hvs, hr', hn, rfl, rfl, rfl⟩,
    w, w.le_refl, rfl, rfl, hX.append (.answer a), numeric_inject hn⟩

/-! ## Locality -/

theorem Reader.byte_agree {F : Block → Int → Prop} {m m' : Mem} (hs : Agree F m m') {vs : List Val}
    {i : Nat} {o : Int} {x : Byte} {a : Access} (h : Reader.byte vs m i o = some (x, a))
    (hF : ∀ b j, Reads [a] b j → F b j) : Reader.byte vs m' i o = some (x, a) := by
  obtain ⟨b, p, hv, hl, rfl⟩ := byte_iff.mp h
  refine byte_iff.mpr ⟨b, p, hv, ?_, rfl⟩
  rw [← hl]
  exact hs.loadbytes fun j h₁ h₂ => hF b j ⟨_, _, by simp, h₁, h₂⟩

theorem Reader.run_agree {α : Type} {F : Block → Int → Prop} {m m' : Mem} (hs : Agree F m m')
    {vs : List Val} : ∀ (r : Reader α) {a : α} {X : Log}, r.run vs m = some (a, X) →
      (∀ b j, Reads X b j → F b j) → r.run vs m' = some (a, X) ∧ ∀ b j, ¬ Writes X b j
  | .done _, _, _, h, _ => by cases h; exact ⟨rfl, fun _ _ => Writes.nil⟩
  | .fail, _, _, h, _ => by cases h
  | .read i o k, a, X, h, hF => by
      simp only [Reader.run] at h ⊢
      obtain ⟨⟨x, c⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨r, Y⟩, h₂, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      have happ : ∀ Z : Log, c :: Z = [c] ++ Z := fun _ => rfl
      obtain ⟨h₂', hw⟩ := run_agree hs (k x) h₂ fun b j hr =>
        hF b j (by rw [happ]; exact Reads.append.mpr (.inr hr))
      rw [byte_agree hs h₁ fun b j hr => hF b j (by rw [happ]; exact Reads.append.mpr (.inl hr))]
      simp only [Option.bind_eq_bind, Option.bind_some, h₂']
      refine ⟨rfl, fun b j => ?_⟩
      rw [happ, Writes.append]
      rintro (hc | hY)
      · obtain ⟨_, _, _, _, rfl⟩ := byte_iff.mp h₁
        obtain ⟨_, _, _, hk, hm, _⟩ := hc
        simp only [List.mem_singleton, Access.bytes.injEq] at hm
        exact hk hm.1
      · exact hw b j hY

theorem Answer.log_silent (a : Answer) : (∀ b j, ¬ Reads a.log b j) ∧ ∀ b j, ¬ Writes a.log b j := by
  unfold Answer.log
  cases a.output with
  | none => exact ⟨fun _ _ => Reads.nil, fun _ _ => Writes.nil⟩
  | some e => exact ⟨fun b j ⟨_, _, h, _⟩ => by simp at h, fun b j ⟨_, _, _, _, h, _⟩ => by simp at h⟩

/-- A model may be used between calls of the unit's own functions. -/
def Model.Local (X : Model) (calm : Calm := {}) : Prop := ∀ name sg vs, Objects.Local (X name sg vs) calm

/-- A reader logs reads only. -/
theorem Reader.run_plain {α : Type} {m : Mem} {vs : List Val} : ∀ (r : Reader α) {a : α} {X : Log},
    r.run vs m = some (a, X) → plain X = true
  | .done _, _, _, h => by cases h; rfl
  | .fail, _, _, h => by cases h
  | .read i o k, a, X, h => by
      simp only [Reader.run] at h
      obtain ⟨⟨x, c⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨r, Y⟩, h₂, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨_, _, _, _, rfl⟩ := byte_iff.mp h₁
      have := run_plain (k x) h₂
      simpa [plain] using this

theorem Answer.log_plain (a : Answer) : plain a.log = true := by
  unfold Answer.log
  cases a.output <;> rfl

theorem Library.local (L : Library) : L.model.Local := by
  intro name sg vs
  refine After.of_plain ?_ fun m v m₁ X h => ?_
  case refine_2 =>
    obtain ⟨as, a, Y, has, hr, hn, rfl, rfl, rfl⟩ := Library.model_iff.mp h
    rw [plain_append, Reader.run_plain _ hr, Answer.log_plain]
    rfl
  intro m v m₁ X h
  obtain ⟨as, a, Y, has, hr, hn, rfl, rfl, rfl⟩ := Library.model_iff.mp h
  refine ⟨fun _ _ h => absurd h Reads.nil, fun _ _ h => absurd h Writes.nil, fun _ _ => .refl, fun _ _ _ => rfl,
    fun _ => .refl _, fun F m' hs hF => ?_⟩
  have hr' := (Reader.run_agree hs _ hr fun b j h => hF b j (.inl (Reads.append.mpr (.inl h)))).1
  exact ⟨m', Library.model_iff.mpr ⟨as, a, Y, has, hr', hn, rfl, rfl, rfl⟩, hs⟩

/-- Every call is local, with external functions too. -/
theorem callWith_local {X : Model} {calm : Calm} (hX : X.Local calm) {N : Names} {Λ : Layout} {code : Block → Option Callee}
    (hc : ∀ b f, code b = some (.defined f) → nested f.fd_body = []) :
    ∀ n, LocalOracle (callWith X N Λ code n) calm
  | 0 => fun _ _ _ => .none
  | n+1 => fun b t vs => by
      simp only [callWith]
      refine After.fixed fun c hb => ?_
      cases c with
      | defined f =>
        exact After.fixed fun _ _ =>
          runFun_local (callWith_local hX hc n) (hc b f hb) n vs
      | external name u =>
        refine After.fixed fun _ _ => ?_
        cases t <;> first | exact .none | exact hX _ _ _

/-! ## The laws of external calls -/

section Laws
open LCC.Val (Meminj)

/-- The relation that CompCert expects of an external function. -/
def Library.sem (L : Library) (name : String) (sg : Signature) : ExtcallSem :=
  fun _ vs m t v m' => ∃ X, L.model name sg vs m = some (v, m', X) ∧ t = events X

theorem Reader.run_iff {α : Type} {vs : List Val} {m : Mem} {i : Nat} {o : Int} {k : Byte → Reader α}
    {a : α} {X : Log} : (Reader.read i o k).run vs m = some (a, X) ↔
      ∃ x c Y, byte vs m i o = some (x, c) ∧ (k x).run vs m = some (a, Y) ∧ X = c :: Y := by
  simp only [Reader.run]
  constructor
  · intro h
    obtain ⟨⟨x, c⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨r, Y⟩, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨x, c, Y, h₁, h₂, rfl⟩
  · rintro ⟨x, c, Y, h₁, h₂, rfl⟩
    simp only [h₁, h₂, Option.bind_eq_bind, Option.bind_some]
    rfl

theorem Reader.run_events {α : Type} {vs : List Val} {m : Mem} : ∀ (r : Reader α) {a : α} {X : Log},
    r.run vs m = some (a, X) → events X = []
  | .done _, _, _, h => by cases h; rfl
  | .fail, _, _, h => by cases h
  | .read i o k, a, X, h => by
      obtain ⟨x, c, Y, h₁, h₂, rfl⟩ := run_iff.mp h
      obtain ⟨_, _, _, _, rfl⟩ := byte_iff.mp h₁
      have := run_events (k x) h₂
      simpa only [events, List.filterMap_cons] using this

/-- The visible part of a call is its answer's line. -/
theorem Library.sem_iff {ge : Senv.T} {vs : List Val} {m m' : Mem} {t : Trace} {v : Val} :
    L.sem name sg ge vs m t v m' ↔ ∃ as a Y, vs.mapM Arg.of = some as ∧
      (L name sg as).run vs m = some (a, Y) ∧ numeric a.value sg.sig_res = true ∧
      v = a.value ∧ m' = m ∧ t = events a.log := by
  constructor
  · rintro ⟨X, h, rfl⟩
    obtain ⟨as, a, Y, has, hr, hn, rfl, rfl, rfl⟩ := Library.model_iff.mp h
    exact ⟨as, a, Y, has, hr, hn, rfl, rfl, by rw [events_append, Reader.run_events _ hr]; rfl⟩
  · rintro ⟨as, a, Y, has, hr, hn, rfl, rfl, rfl⟩
    exact ⟨_, Library.model_iff.mpr ⟨as, a, Y, has, hr, hn, rfl, rfl, rfl⟩, by
      rw [events_append, Reader.run_events _ hr]; rfl⟩

/-- A memory that has the bytes gives the same run. -/
theorem Reader.run_of_byte {α : Type} {m m' : Mem} {vs vs' : List Val}
    (hb : ∀ {i o x a}, byte vs m i o = some (x, a) → ∃ a', byte vs' m' i o = some (x, a')) :
    ∀ (r : Reader α) {a : α} {X : Log}, r.run vs m = some (a, X) → ∃ X', r.run vs' m' = some (a, X')
  | .done _, _, _, h => by cases h; exact ⟨[], rfl⟩
  | .fail, _, _, h => by cases h
  | .read i o k, a, X, h => by
      obtain ⟨x, c, Y, h₁, h₂, rfl⟩ := run_iff.mp h
      obtain ⟨c', h₁'⟩ := hb h₁
      obtain ⟨Y', h₂'⟩ := run_of_byte hb (k x) h₂
      exact ⟨_, run_iff.mpr ⟨x, c', Y', h₁', h₂', rfl⟩⟩

theorem args_lessdef : ∀ {vs vs' : List Val} {as : List Arg}, vs.mapM Arg.of = some as →
    Val.lessdef_list vs vs' → vs' = vs
  | [], _, _, _, .lessdef_list_nil => rfl
  | v :: vs, _, _, h, .lessdef_list_cons hv hvs => by
      simp only [List.mapM_cons] at h
      obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨as, has, h⟩ := Option.bind_eq_some_iff.mp h
      cases hv with
      | lessdef_refl => rw [args_lessdef has hvs]
      | lessdef_undef => contradiction

theorem inject_list_forall2 {f : Meminj} {vs vs' : List Val} (h : Val.inject_list f vs vs') :
    ListForall2 (Val.inject f) vs vs' := by
  induction h with
  | inject_list_nil => exact .nil
  | inject_list_cons hv _ ih => exact .cons hv ih

theorem answer_output {ge : Senv.T} {a : Answer} {t : Trace} (h : MatchTraces ge (events a.log) t) :
    t = events a.log := by
  unfold Answer.log at h ⊢
  cases ho : a.output with
  | none => rw [ho] at h; cases h; rfl
  | some e => rw [ho] at h; cases h; rfl

/-- These functions satisfy everything that CompCert assumes of external functions. -/
theorem Library.properties (L : Library) (name : String) (sg : Signature) :
    ExtcallProperties (L.sem name sg) sg where
  ec_well_typed := by
    intro _ _ _ _ _ _ h
    obtain ⟨as, a, Y, -, -, hn, rfl, -, -⟩ := Library.sem_iff.mp h
    exact numeric_type hn
  ec_symbols_preserved := fun _ _ _ _ _ _ _ _ h => h
  ec_valid_block := by
    intro _ _ _ _ _ _ _ h hv
    obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := Library.sem_iff.mp h
    exact hv
  ec_max_perm := by
    intro _ _ _ _ _ _ _ _ _ h _ hp
    obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := Library.sem_iff.mp h
    exact hp
  ec_readonly := by
    intro _ _ _ _ _ _ _ _ _ _ h _ hl _
    obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := Library.sem_iff.mp h
    exact hl
  ec_mem_extends := by
    intro ge vs m t v m₂ m' vs' h he hvs
    obtain ⟨as, a, Y, has, hr, hn, rfl, rfl, rfl⟩ := Library.sem_iff.mp h
    cases args_lessdef has hvs
    obtain ⟨Y', hr'⟩ := Reader.run_of_byte (m' := m') (vs' := vs) (fun hb => by
      obtain ⟨b, p, hv, hl, rfl⟩ := Reader.byte_iff.mp hb
      exact ⟨_, Reader.byte_iff.mpr ⟨b, p, hv, loadbytes_byte (Mem.loadbytes_extends he hl), rfl⟩⟩) _ hr
    exact ⟨a.value, m', Library.sem_iff.mpr ⟨as, a, Y', has, hr', hn, rfl, rfl, rfl⟩,
      .lessdef_refl _, he, Mem.unchanged_on_refl _ _⟩
  ec_mem_inject := by
    intro ge₁ ge₂ vs m t v m₂ f m' vs' _ h hm hvs
    obtain ⟨as, a, Y, has, hr, hn, rfl, rfl, rfl⟩ := Library.sem_iff.mp h
    have hvs := inject_list_forall2 hvs
    obtain ⟨Y', hr'⟩ := Reader.run_of_byte (m' := m') (vs' := vs') (fun hb => by
      obtain ⟨_, _, _, _, rfl, _, hb'⟩ := Reader.byte_inject hm hvs hb
      exact ⟨_, hb'⟩) _ hr
    refine ⟨f, a.value, m', Library.sem_iff.mpr ⟨as, a, Y', args_inject has hvs, hr', hn, rfl, rfl, rfl⟩,
      numeric_inject hn, hm, Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _,
      LCC.inject_incr_refl f, fun _ _ _ h₁ h₂ => ?_⟩
    rw [h₁] at h₂; contradiction
  ec_trace_length := by
    intro _ _ _ _ _ _ h
    obtain ⟨_, a, _, _, _, _, _, _, rfl⟩ := Library.sem_iff.mp h
    unfold Answer.log
    cases a.output <;> simp [events]
  ec_receptive := by
    intro ge vs m t₁ v m₁ t₂ h ht
    obtain ⟨as, a, Y, has, hr, hn, rfl, rfl, rfl⟩ := Library.sem_iff.mp h
    cases answer_output ht
    exact ⟨_, _, h⟩
  ec_determ := by
    intro ge vs m t₁ v₁ m₁ t₂ v₂ m₂ h₁ h₂
    obtain ⟨X, h₁, rfl⟩ := h₁
    obtain ⟨X', h₂, rfl⟩ := h₂
    rw [h₁] at h₂
    cases h₂
    refine ⟨?_, fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨as, a, Y, has, hr, hn, rfl, rfl, rfl⟩ := Library.model_iff.mp h₁
    rw [events_append, Reader.run_events _ hr]
    unfold Answer.log
    cases a.output with
    | none => exact .match_traces_E0
    | some e => exact .match_traces_annot _ _

/-- An instance for CompCert's semantics. Inline assembly has no behavior. -/
@[reducible] def Library.calls (L : Library) : ExternalCalls where
  external_functions_sem := L.sem
  external_functions_properties := L.properties
  inline_assembly_sem _ _ := fun _ _ _ _ _ _ => False
  inline_assembly_properties _ _ := by constructor <;> intros <;> contradiction

end Laws

end LCC.Cparser.CSemantics.Objects
