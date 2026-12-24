/- External functions which write memory, such as `memcpy` and `strcpy`. Their
   effect names places by argument and offset, so it is the same thing for
   Asm values and for machine words. A run has to show that they write to
   data of active functions, to variables and to blocks from `malloc`, as for
   guarded lines. -/
import LCC.X86.Binary.Calls.Copy
import LCC.X86.AsmexpandProof.Strict
import LCC.X86.AsmexpandProof.Writer

namespace LCC.Binary.Calls

open Asm AsmexpandProof
open AsmexpandProof.Open (Meaning)
open LCC.Cparser.CSemantics.Objects (Writer Effect Result target target_iff)

/-- Pieces for places at offsets from arguments. -/
abbrev Writes := List (Nat × Int × LCC.Cparser.CSemantics.Objects.Piece)

/-! ## What external functions do -/

/-- External functions that read and print, or that write memory too. -/
inductive Service where
  | reads (F : Meaning)
  | writes (W : Writer)

instance : Coe Meaning Service := ⟨.reads⟩

/-- A step of the expanded Asm: of `Raw.semantics` or of `Strict.semantics`. -/
def Service.tick (F : Service) (H : Raw.Marks) (ge : genv) (st : Asm.State) : Option (Asm.State × Trace) :=
  match F with
  | .reads F => Raw.tick F H ge st
  | .writes W => Strict.tick (Open.change W) H ge st

def Service.Step (F : Service) (H : Raw.Marks) (ge : genv) (s : Asm.State) (t : Trace) (s' : Asm.State) : Prop :=
  F.tick H ge s = some (s',t)

def Service.semantics (F : Service) (H : Raw.Marks) (p : Asm.program) : Smallstep.Semantics :=
  match F with
  | .reads F => Raw.semantics F H p
  | .writes W => Strict.semantics (Open.change W) H p

/-- A call of a function that is not in the image. -/
def Service.call (F : Service) (name : String) (sg : Signature) (rs : regset) (m : LCC.Mem) : Option (Asm.State × Trace) :=
  match F with
  | .reads F => Open.answer F name sg rs m
  | .writes W => Write.serve (Open.change W) name sg rs m

theorem Service.tick_inv {F : Service} {H ge rs m st' t} (h : F.tick H ge (.State rs m) = some (st',t)) :
    (∃ f : Meaning, Raw.tick f H ge (.State rs m) = some (st',t) ∧
      ∀ name sg, Open.entered ge rs = some (name,sg) → F = .reads f) ∨
    ∃ name sg, Open.entered ge rs = some (name,sg) ∧ F.call name sg rs m = some (st',t) := by
  cases F with
  | reads f => exact .inl ⟨f,h,fun _ _ _ => rfl⟩
  | writes W =>
    rcases Strict.tick_inv h with ⟨none,h⟩ | h
    · exact .inl ⟨_,h,fun _ _ e => nomatch none.symm.trans e⟩
    · exact .inr h

theorem Service.tick_congr {F : Service} {H K : Raw.Marks} {ge : genv}
    (h : ∀ rs, Raw.copyAt H ge rs = Raw.copyAt K ge rs) : F.tick H ge = F.tick K ge := by
  have raw : ∀ f, Raw.tick f H ge = Raw.tick f K ge := by
    intro f
    funext st
    cases st with
    | State rs m => unfold Raw.tick; dsimp only; rw [h]
  cases F with
  | reads f => exact raw f
  | writes W =>
    funext st
    cases st with
    | State rs m =>
    unfold Service.tick
    dsimp only
    unfold Strict.tick
    dsimp only
    rw [raw]

/-! ## The machine side -/

/-- The word at offset o from argument i. -/
def reach (ws : List Word) (i : Nat) (o : Int) : Word := ws.getD i 0 + BitVec.ofInt 64 o

/-- The bytes of a piece. -/
def poured (ws : List Word) (mm : Machine.Mem) : LCC.Cparser.CSemantics.Objects.Piece → Bytes
  | .bytes xs => xs.map (·.toNat)
  | .copy i o n => Machine.fetch mm (reach ws i o).toNat n

/-- All pieces are written one after the other. -/
def pour (ws : List Word) : Writes → Machine.Mem → Machine.Mem
  | [], mm => mm
  | w :: rest, mm => pour ws rest (write mm (reach ws w.1 w.2.1).toNat (poured ws mm w.2.2))

/-- The word which is returned. -/
def Returns (ws : List Word) : Result → Word → Prop
  | .number v, x => match v with
    | .Vint n => low x = n
    | .Vlong n => x = n
    | .Vfloat f => x = Float.to_bits f
    | .Vsingle f => low x = Float32'.to_bits f
    | _ => True
  | .pointer i o, x => x = reach ws i o

/-- Everything that is written, and every copied piece, is in this memory. -/
def Covered (visible : Nat → Prop) (ws : List Word) (writes : Writes) : Prop :=
  ∀ w ∈ writes, match w.2.2 with
    | .bytes xs => ∀ k < xs.length, visible ((reach ws w.1 w.2.1).toNat + k)
    | .copy i o n => ∀ k < n, visible ((reach ws w.1 w.2.1).toNat + k) ∧ visible ((reach ws i o).toNat + k)

/-! ## The condition on the run -/

/-- The value at offset o from argument i. -/
def aim (vs : List Val) (i : Nat) (o : Int) : Val :=
  match vs[i]? with
  | some (.Vptr b p) => .Vptr b (POfs.add p (POfs.repr o))
  | _ => .Vundef

def source (vs : List Val) : LCC.Cparser.CSemantics.Objects.Piece → Val
  | .bytes _ => .Vundef
  | .copy i o _ => aim vs i o

/-- Each piece goes to a variable, to a block or to the data of an active
    function, and is copied from there. The registers are those at the entry
    of the function. -/
def Pours (T : List Fn) (V : List Var) (rs : regset) (vs : List Val) : Writes → LCC.Mem → Prop
  | [], _ => True
  | w :: ws, m => ∀ ys X, w.2.2.Holds vs m ys X → (ys = [] → Pours T V rs vs ws m) ∧
      ∀ b d m', aim vs w.1 w.2.1 = .Vptr b d → ys ≠ [] → Mem.storebytes m b (POfs.unsigned d) ys = some m' →
        (∀ i o n, w.2.2 = .copy i o n → From V rs m ys.length (aim vs i o)) ∧
          Into T V rs m (.entry []) ys.length ys (source vs w.2.2) (.Vptr b d) ∧ Pours T V rs vs ws m'

def pours (T : List Fn) (V : List Var) (sp : Val) (vs : List Val) : Writes → LCC.Mem → Bool
  | [], _ => true
  | w :: ws, m =>
    match w.2.2.fetch vs m with
    | none => true
    | some (ys,_) => if ys = [] then pours T V sp vs ws m else
      match aim vs w.1 w.2.1 with
      | .Vptr b d =>
        match Mem.storebytes m b (POfs.unsigned d) ys with
        | some m' => (match w.2.2 with | .copy i o _ => takes V sp m ys.length (aim vs i o) | .bytes _ => true) &&
            puts T V sp m (.entry []) ys.length ys (source vs w.2.2) (.Vptr b d) && pours T V sp vs ws m'
        | none => true
      | _ => true

theorem pours_sound {T V} {rs : regset} {vs : List Val} : ∀ {ws : Writes} {m : LCC.Mem},
    pours T V (rs (.IR .RSP)) vs ws m = true → Pours T V rs vs ws m
  | [], _, _ => trivial
  | w :: ws, m, h => by
    intro ys X hh
    rw [pours, LCC.Cparser.CSemantics.Objects.Piece.fetch_iff.mpr hh] at h
    dsimp only at h
    refine ⟨fun e => ?_,fun b d m' ha hn hs => ?_⟩
    · rw [if_pos e] at h
      exact pours_sound h
    · rw [if_neg hn, ha] at h
      dsimp only at h
      rw [hs] at h
      obtain ⟨h1,h3⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h1
      refine ⟨fun i o n e => ?_,puts_sound h2,pours_sound h3⟩
      rw [e] at h1
      exact takes_sound h1

/-- The condition at the entry of a function which writes. -/
def Service.Sound (F : Service) (T : List Fn) (V : List Var) (ge : genv) : Asm.State → Prop
  | .State rs m => ∀ W, F = .writes W → ∀ name sg, Open.entered ge rs = some (name,sg) →
      ∀ b sp ps vs as e X, rs (.IR .RSP) = .Vptr b sp → Open.places sg = some ps →
        ps.mapM (Open.Place.read rs m b sp) = some vs → vs.mapM LCC.Cparser.CSemantics.Objects.Arg.of = some as →
          (W name sg as).run vs m = some (e,X) → Pours T V rs vs e.writes m

def Service.sound (F : Service) (T : List Fn) (V : List Var) (ge : genv) : Asm.State → Bool
  | .State rs m =>
    match F with
    | .reads _ => true
    | .writes W =>
      match Open.entered ge rs, rs (.IR .RSP) with
      | some (name,sg), .Vptr b sp =>
        match (Open.places sg).bind fun ps => ps.mapM (Open.Place.read rs m b sp) with
        | some vs =>
          match (vs.mapM LCC.Cparser.CSemantics.Objects.Arg.of).bind fun as => (W name sg as).run vs m with
          | some (e,_) => pours T V (rs (.IR .RSP)) vs e.writes m
          | none => true
        | none => true
      | _, _ => true

theorem Service.sound_sound {F : Service} {T V ge st} (h : F.sound T V ge st = true) : F.Sound T V ge st := by
  cases st with
  | State rs m =>
  intro W hF name sg hen b sp ps vs as e X hs hp hv has hr
  subst hF
  unfold Service.sound at h
  dsimp only at h
  rw [hen, hs] at h
  dsimp only at h
  rw [hp] at h
  dsimp only [Option.bind_some] at h
  rw [hv] at h
  dsimp only at h
  rw [has] at h
  dsimp only [Option.bind_some] at h
  rw [hr] at h
  dsimp only at h
  rw [← hs] at h
  exact pours_sound h

/-! ## Both memories -/

theorem Rel.reach {w : World} {b p} {ws : List Word} {i : Nat} (h : Rel w (.Vptr b p) (ws.getD i 0)) (o : Int) :
    Rel w (.Vptr b (POfs.add p (POfs.repr o))) (reach ws i o) := by
  intro a ha
  unfold Calls.reach
  rw [h a ha]
  exact BitVec.add_assoc ..

/-- Words which stand for the values in the same places. -/
def Stand (w : World) (vs : List Val) (ws : List Word) : Prop := ∀ (i : Nat) v, vs[i]? = some v → Rel w v (ws.getD i 0)

theorem Stand.of_zip {w : World} : ∀ {vs : List Val} {ws : List Word}, vs.length = ws.length →
    (∀ x ∈ vs.zip ws, Rel w x.1 x.2) → Stand w vs ws
  | [], _, _, _ => fun i v h => nomatch (List.getElem?_nil (i := i)).symm.trans h
  | v :: vs, [], h, _ => nomatch h
  | v :: vs, x :: ws, hl, h => by
    intro i u hi
    cases i with
    | zero => cases hi; exact h _ (.head _)
    | succ i => exact Stand.of_zip (Nat.succ.inj hl) (fun y hy => h y (.tail _ hy)) i u hi

theorem target_aim {vs : List Val} {i : Nat} {o : Int} {b : LCC.Block} {q : Int} (h : target vs i o = some (b,q)) :
    ∃ p, vs[i]? = some (.Vptr b p) ∧ aim vs i o = .Vptr b (POfs.add p (POfs.repr o)) ∧
      q = POfs.unsigned (POfs.add p (POfs.repr o)) := by
  obtain ⟨p,hv,hq⟩ := target_iff.mp h
  refine ⟨p,hv,?_,hq⟩
  unfold aim
  rw [hv]

theorem matched_bytes {w : World} (xs : List Byte) : Matched (CleanCell w) (inj_bytes xs) (xs.map (·.toNat)) := by
  refine ⟨by unfold inj_bytes; rw [List.length_map, List.length_map],fun k c y hc hy => ?_⟩
  unfold inj_bytes at hc
  rw [List.getElem?_map] at hc hy
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hc
  rw [hx] at hy
  cases hy
  exact ⟨trivial,rfl⟩

theorem Matched.cell {w : World} {cs : List Memval} {ys : Bytes} (h : Matched (CleanCell w) cs ys) : Matched (MRel w) cs ys :=
  ⟨h.1,fun k c y hc hy => (h.2 k c y hc hy).cell⟩

/-- **The effect in Asm memory and the same effect in machine memory.** -/
theorem Scene.pours {E : Env} {ge : genv} (good : E.Good ge) (len : ∀ f ∈ E.table, f.lines.length < 2^64)
    {rs : regset} {e : Nat} {cs args result} (sp : rs (.IR .RSP) = .Vptr E.w.stk (ofs (e : Int))) (low : e ≤ E.w.depth)
    {vs : List Val} {ws : List Word} (alike : Stand E.w vs ws) :
    ∀ {writes : Writes} {m m' : LCC.Mem} {mm : Machine.Mem} {ps}, Scene E m mm (.entry []) e cs args result →
      Pours E.table E.vars rs vs writes m → patches vs writes m = some ps → patch ps m = some m' →
      Scene E m' (pour ws writes mm) (.entry []) e cs args result
  | [], _, _, _, _, h, _, hp, hs => by
    cases hp
    cases hs
    exact h
  | w :: writes, m, m', mm, ps, h, fair, hp, hs => by
    have := outer_eq
    have limit := good.fits.limit
    have formed : (Abs.entry []).Formed := by decide
    have deep : E.Backed e := fun i hi _ => Nat.le_trans hi low
    obtain ⟨ys,X,hh,hp⟩ := patches_cons.mp hp
    obtain ⟨skip,go⟩ := fair ys X hh
    rcases hp with ⟨rfl,hp⟩ | ⟨pos,b,q,m₁,qs,ht,hst,hq,rfl⟩
    · have empty : poured ws mm w.2.2 = [] := by
        generalize w.2.2 = piece at hh ⊢
        generalize hy : ([] : List Memval) = ys at hh
        cases hh with
        | bytes xs => rw [show xs = [] from List.map_eq_nil_iff.mp hy.symm]; rfl
        | none => rfl
        | copy _ hl => rw [← hy] at hl; exact absurd (loadbytes_inv hl).2.1 (by simp)
      have same : ∀ p, write mm p [] = mm := fun p => funext fun a => write_other (by simp only [List.length_nil]; omega)
      rw [pour, empty, same]
      exact Scene.pours good len sp low alike h (skip rfl) hp hs
    · obtain ⟨m₂,hs₂,hr⟩ := patch_cons.mp hs
      cases hst.symm.trans hs₂
      obtain ⟨p,hv,haim,rfl⟩ := target_aim ht
      obtain ⟨readable,writable,rest⟩ := go _ _ _ haim (List.ne_nil_of_length_pos pos) hst
      rw [pour]
      refine Scene.pours good len sp low alike ?_ rest hq hr
      have hy := (alike _ _ hv).reach w.2.1
      generalize w.2.2 = piece at hh readable writable ⊢
      have done : ∀ {xs : Bytes}, Matched (MRel E.w) ys xs → (∀ sb so, Calls.source vs piece = .Vptr sb so →
          (E.w.place sb).isSome = true → Matched (CleanCell E.w) ys xs) →
          Scene E m₁ (write mm (reach ws w.1 w.2.1).toNat xs) (.entry []) e cs args result := fun hv global =>
        h.target good len formed low deep pos rfl hy hv (storebytes_put hst) (writable.goal good sp h.data hv global)
      cases hh with
      | bytes xs => exact done (matched_bytes xs).cell fun _ _ e => nomatch e
      | none => exact absurd pos (by simp)
      | @copy i o n b' q' _ ht' hl =>
        obtain ⟨p',hv',haim',rfl⟩ := target_aim ht'
        have hlen : ys.length = n + 1 := (loadbytes_inv hl).2.1
        have hf := readable _ _ _ rfl
        rw [haim'] at hf
        have hn : 0 < ys.length := pos
        rw [← hlen] at hl
        obtain ⟨hm,global⟩ := h.source good (by omega) deep hn (hf.reads good sp h.data deep (by omega) hn)
          ((alike _ _ hv').reach o) hl
        unfold poured
        rw [← hlen]
        refine done hm fun sb so e => ?_
        rw [show Calls.source vs (.copy i o (n+1)) = aim vs i o from rfl, haim'] at e
        cases e
        exact global

end LCC.Binary.Calls
