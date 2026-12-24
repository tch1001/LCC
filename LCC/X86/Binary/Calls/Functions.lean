/- External functions which obey the contract exist. A machine function only
   sees words and bytes, so its meaning has to give one answer to all
   abstract views of the same machine state. This holds for the console
   functions, also when several signatures share the entry of `printf`. -/
import LCC.X86.Binary.Calls.ImageExternal
import LCC.X86.AsmexpandProof.Library
import LCC.Cparser.ObjectConsole

namespace LCC.Binary.Calls

open Asm AsmexpandProof
open AsmexpandProof.Open (Meaning Place places outcome)
open LCC.Cparser.CSemantics.Objects (Arg Reader Library Answer events)
open LCC.Cparser.CSemantics.Objects

/-! ## From one answer to a function -/

/-- An answer which the contract asks for in a machine state. -/
def Asked (F : Meaning) (L : Parts) (D : Domain) (bias depth : Nat) (s₀ s : State) (name : String) (sg : Signature)
    (v : Val) (tr : Trace) : Prop :=
  ∃ H a ps vs m, L.gate a name sg ∧ places sg = some ps ∧ Granted D bias depth s₀ H s a sg ∧
    Val.has_type_list vs (proj_sig_args sg) ∧ Seen (Visible L bias s₀ H s) s.mem vs (ps.map (·.word s)) m ∧
    F name sg vs m = some (v,tr)

/-- No machine state asks for two different answers. -/
def Coherent (F : Meaning) (L : Parts) (D : Domain) (bias depth : Nat) (s₀ : State) : Prop :=
  ∀ s name sg v tr name' sg' v' tr', Asked F L D bias depth s₀ s name sg v tr →
    Asked F L D bias depth s₀ s name' sg' v' tr' → v = v' ∧ tr = tr'

/-- A word which shows a value. -/
def shown : Val → Word
  | .Vint n => n.setWidth 64
  | .Vlong n => n
  | .Vfloat f => Float.to_bits f
  | .Vsingle f => (Float32'.to_bits f).setWidth 64
  | _ => 0

theorem shows_shown (v : Val) : Shows v (shown v) := by
  have low_wide (n : LCC.Int32) : low (n.setWidth 64) = n := by
    unfold low
    rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq]
  cases v with
  | Vint n => exact low_wide n
  | Vsingle f => exact low_wide _
  | Vlong | Vfloat => rfl
  | _ => trivial

/-- Return with a value in both result registers. -/
def answered (v : Val) (s : State) : State :=
  { s with
    rip := BitVec.ofNat 64 (read s.mem (s.regs rsp).toNat 8)
    regs := fun r => if r = rsp then s.regs rsp + 8 else if r = 0 then shown v else s.regs r
    xmm := fun r => if r = 0 then shown v else s.xmm r }

theorem answered_rip (v : Val) (s : State) :
    (answered v s).rip = BitVec.ofNat 64 (read s.mem (s.regs rsp).toNat 8) := by simp only [answered]

theorem answered_mem (v : Val) (s : State) : (answered v s).mem = s.mem := by simp only [answered]

theorem answered_answers {D : Domain} {depth : Nat} {s₀ s : State} {H} (sg : Signature) (v : Val) (h : D.ready H s.mem) :
    Answered D depth s₀ H s (answered v s) sg v := by
  have regs (r : Reg) : (answered v s).regs r = if r = rsp then s.regs rsp + 8 else if r = 0 then shown v else s.regs r := rfl
  have xmm (r : Reg) : (answered v s).xmm r = if r = 0 then shown v else s.xmm r := rfl
  have h0 : ¬ (0 : Reg) = rsp := by decide
  refine ⟨⟨answered_rip v s,?_,?_,fun a _ _ => by rw [answered_mem]⟩,?_,by rw [answered_mem]; exact h⟩
  rotate_right
  · have : result sg (answered v s) = shown v := by
      unfold result
      split
      · rw [xmm, if_pos rfl]
      · rw [regs, if_neg h0, if_pos rfl]
    rw [this]
    exact shows_shown v
  · rw [regs, if_pos rfl]
  · intro r hr
    have : r ≠ rsp ∧ r ≠ 0 := by revert r; decide
    rw [regs, if_neg this.1, if_neg this.2]

/-- A coherent meaning is the meaning of some machine functions. -/
theorem Coherent.answering {F L D bias depth s₀} (h : Coherent F L D bias depth s₀) :
    ∃ call : State → State × Trace, ∀ a name sg ps, L.gate a name sg → places sg = some ps →
      ∀ H s, Granted D bias depth s₀ H s a sg →
      ∀ vs m v tr, Val.has_type_list vs (proj_sig_args sg) → Seen (Visible L bias s₀ H s) s.mem vs (ps.map (·.word s)) m →
        F name sg vs m = some (v,tr) → Answered D depth s₀ H s (call s).1 sg v ∧ (call s).2 = tr := by
  classical
  let some' (s : State) := ∃ x : String × Signature × Val × Trace, Asked F L D bias depth s₀ s x.1 x.2.1 x.2.2.1 x.2.2.2
  refine ⟨fun s => if h : some' s then (answered h.choose.2.2.1 s,h.choose.2.2.2) else (s,E0),?_⟩
  intro a name sg ps hg hp H s granted vs m v tr ht hs hF
  have asked : Asked F L D bias depth s₀ s name sg v tr := ⟨H,a,ps,vs,m,hg,hp,granted,ht,hs,hF⟩
  have he : some' s := ⟨(name,sg,v,tr),asked⟩
  obtain ⟨hv,htr⟩ := h _ _ _ _ _ _ _ _ _ he.choose_spec asked
  beta_reduce
  rw [dif_pos he, hv, htr]
  exact ⟨answered_answers sg v granted.ready,rfl⟩

/-- The same without `malloc` and `free` among them. -/
theorem Coherent.obeys {F L D bias depth s₀} (h : Coherent F L D bias depth s₀)
    (plain : ∀ a name sg, L.gate a name sg → managing name = false) :
    ∃ call, Obeys F L D bias depth s₀ call := by
  obtain ⟨call,hc⟩ := h.answering
  exact ⟨call,fun _ e a name sg ps hg _ => by cases e; exact hc a name sg ps hg,fun _ e => (nomatch e),fun a sg hg => (nomatch plain _ _ _ hg),
    fun a sg hg => (nomatch plain _ _ _ hg)⟩

/-! ## Places of arguments -/

def floating : Typ → Bool
  | .Tfloat | .Tsingle => true
  | _ => false

def placeOf : Rpair loc → Option Place
  | .One (.R r) => match preg_of r with
    | .IR i => some (.int i)
    | .FR f => some (.float f)
    | _ => none
  | .One (.S .Outgoing ofs ty) =>
    if 0 ≤ ofs ∧ (ty = .Tint ∨ ty = .Tlong ∨ ty = .Tfloat ∨ ty = .Tsingle) then some (.stack (4*ofs).toNat ty) else none
  | _ => none

theorem places_eq (sg : Signature) : places sg = (loc_arguments_elf64 (proj_sig_args sg) 0 0 0).mapM placeOf := rfl

/-- The next place, up to the type of a stack slot, and where the search
    goes on: this depends on the class of the type alone. -/
private theorem next_place {t : Typ} {tys : List Typ} {ir fr ofs : Int} {ps : List Place}
    (h : (loc_arguments_elf64 (t :: tys) ir fr ofs).mapM placeOf = some ps) :
    ∃ p qs, ps = p :: qs ∧
      (match (if floating t then list_nth_z float_param_regs_elf64 fr else list_nth_z int_param_regs_elf64 ir) with
      | some r => placeOf (.One (.R r)) = some p ∧
          (loc_arguments_elf64 tys (if floating t then ir else ir + 1) (if floating t then fr + 1 else fr) ofs).mapM placeOf = some qs
      | none => (∃ ty, p = .stack (4*ofs).toNat ty) ∧ (loc_arguments_elf64 tys ir fr (ofs + 2)).mapM placeOf = some qs) := by
  have slot {ty p} (h : placeOf (.One (.S .Outgoing ofs ty)) = some p) : ∃ ty, p = .stack (4*ofs).toNat ty := by
    dsimp only [placeOf] at h
    split at h
    · exact ⟨_,(Option.some.inj h).symm⟩
    · contradiction
  cases t <;> simp only [loc_arguments_elf64] at h <;> simp only [floating, if_true, Bool.false_eq_true, if_false] <;>
    split at h <;> rename_i he <;> simp only [he] <;> rw [List.mapM_cons] at h <;>
    obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h <;>
    obtain ⟨qs,hq,h⟩ := Option.bind_eq_some_iff.mp h <;>
    cases h <;>
    first
      | exact ⟨p,qs,rfl,slot hp,hq⟩
      | exact ⟨p,qs,rfl,hp,hq⟩

/-- If the types up to one argument are of the same classes in two
    signatures, then it is in the same place. -/
theorem places_alike {i : Nat} : ∀ {tys tys' : List Typ} {ir fr ofs : Int} {ps ps' : List Place},
    (∀ j ≤ i, ∃ t t', tys[j]? = some t ∧ tys'[j]? = some t' ∧ floating t = floating t') →
    (loc_arguments_elf64 tys ir fr ofs).mapM placeOf = some ps →
    (loc_arguments_elf64 tys' ir fr ofs).mapM placeOf = some ps' →
    ∃ p p', ps[i]? = some p ∧ ps'[i]? = some p' ∧ ∀ s, p.word s = p'.word s := by
  induction i with
  | zero =>
    intro tys tys' ir fr ofs ps ps' h h1 h2
    obtain ⟨t,t',ht,ht',hf⟩ := h 0 (Nat.le_refl _)
    cases tys with | nil => exact nomatch ht | cons u tys =>
    cases tys' with | nil => exact nomatch ht' | cons u' tys' =>
    cases ht; cases ht'
    obtain ⟨p,qs,rfl,k1⟩ := next_place h1
    obtain ⟨p',qs',rfl,k2⟩ := next_place h2
    rw [← hf] at k2
    refine ⟨p,p',rfl,rfl,fun s => ?_⟩
    split at k1 <;> rename_i he <;> simp only [he] at k2
    · cases Option.some.inj (k1.1.symm.trans k2.1)
      rfl
    · obtain ⟨⟨_,rfl⟩,_⟩ := k1
      obtain ⟨⟨_,rfl⟩,_⟩ := k2
      rfl
  | succ i ih =>
    intro tys tys' ir fr ofs ps ps' h h1 h2
    obtain ⟨t,t',ht,ht',hf⟩ := h 0 (Nat.zero_le _)
    cases tys with | nil => exact nomatch ht | cons u tys =>
    cases tys' with | nil => exact nomatch ht' | cons u' tys' =>
    cases ht; cases ht'
    obtain ⟨p,qs,rfl,k1⟩ := next_place h1
    obtain ⟨p',qs',rfl,k2⟩ := next_place h2
    rw [← hf] at k2
    have next : ∀ j ≤ i, ∃ t t', tys[j]? = some t ∧ tys'[j]? = some t' ∧ floating t = floating t' :=
      fun j hj => h (j+1) (Nat.succ_le_succ hj)
    split at k1 <;> rename_i he <;> simp only [he] at k2
    · exact ih next k1.2 k2.2
    · exact ih next k1.2 k2.2

/-! ## Two views of the same words and bytes -/

/-- An argument is the same word in both calls. -/
def Shared (ws ws' : List Word) (i : Nat) : Prop := ∃ w, ws[i]? = some w ∧ ws'[i]? = some w

theorem zip_mem {vs : List Val} {ws : List Word} : ∀ {i : Nat} {v w}, vs[i]? = some v → ws[i]? = some w →
    (v,w) ∈ vs.zip ws := by
  induction vs generalizing ws with
  | nil => intro i v w h; exact absurd h (by simp)
  | cons u vs ih =>
    intro i v w h h'
    cases ws with
    | nil => exact absurd h' (by simp)
    | cons x ws =>
      cases i with
      | zero => cases h; cases h'; exact .head _
      | succ i => exact .tail _ (ih h h')

section Views
variable {seen seen' : Nat → Prop} {mm : Machine.Mem} {vs vs' : List Val} {ws ws' : List Word} {m m' : LCC.Mem}
  (h : Seen seen mm vs ws m) (h' : Seen seen' mm vs' ws' m')
include h h'

theorem Seen.byte_same {i : Nat} (hi : Shared ws ws' i) {o x x' a a'} (hb : Reader.byte vs m i o = some (x,a))
    (hb' : Reader.byte vs' m' i o = some (x',a')) : x = x' := by
  obtain ⟨w,hw,hw'⟩ := hi
  obtain ⟨b,p,hv,hl,_⟩ := Reader.byte_iff.mp hb
  obtain ⟨b',p',hv',hl',_⟩ := Reader.byte_iff.mp hb'
  have e := (h.bytes _ _ _ (zip_mem hv hw) _ _ hl).2
  have e' := (h'.bytes _ _ _ (zip_mem hv' hw') _ _ hl').2
  exact BitVec.eq_of_toNat_eq (e.symm.trans e')

theorem Seen.take_same {i : Nat} (hi : Shared ws ws' i) : ∀ {n : Nat} {o : Int} {acc r r' X X'},
    (Console.take i o n acc).run vs m = some (r,X) → (Console.take i o n acc).run vs' m' = some (r',X') → r = r' := by
  intro n
  induction n with
  | zero => intro o acc r r' X X' hr hr'; cases hr; cases hr'; rfl
  | succ n ih =>
    intro o acc r r' X X' hr hr'
    obtain ⟨x,c,Y,hb,hr,_⟩ := Reader.run_iff.mp hr
    obtain ⟨x',c',Y',hb',hr',_⟩ := Reader.run_iff.mp hr'
    cases h.byte_same h' hi hb hb'
    exact ih hr hr'

theorem Seen.string_same {i : Nat} (hi : Shared ws ws' i) : ∀ {n : Nat} {o : Int} {acc r r' X X'},
    (Console.string i o n acc).run vs m = some (r,X) → (Console.string i o n acc).run vs' m' = some (r',X') → r = r' := by
  intro n
  induction n with
  | zero => intro o acc r r' X X' hr _; cases hr
  | succ n ih =>
    intro o acc r r' X X' hr hr'
    obtain ⟨x,c,Y,hb,hr,_⟩ := Reader.run_iff.mp hr
    obtain ⟨x',c',Y',hb',hr',_⟩ := Reader.run_iff.mp hr'
    cases h.byte_same h' hi hb hb'
    split at hr
    · next hz => rw [if_pos hz] at hr'; cases hr; cases hr'; rfl
    · next hz => rw [if_neg hz] at hr'; exact ih hr hr'

theorem Seen.upTo_same {i : Nat} (hi : Shared ws ws' i) : ∀ {n : Nat} {o : Int} {acc r r' X X'},
    (Console.upTo i o n acc).run vs m = some (r,X) → (Console.upTo i o n acc).run vs' m' = some (r',X') → r = r' := by
  intro n
  induction n with
  | zero => intro o acc r r' X X' hr hr'; cases hr; cases hr'; rfl
  | succ n ih =>
    intro o acc r r' X X' hr hr'
    obtain ⟨x,c,Y,hb,hr,_⟩ := Reader.run_iff.mp hr
    obtain ⟨x',c',Y',hb',hr',_⟩ := Reader.run_iff.mp hr'
    cases h.byte_same h' hi hb hb'
    split at hr
    · next hz => rw [if_pos hz] at hr'; cases hr; cases hr'; rfl
    · next hz => rw [if_neg hz] at hr'; exact ih hr hr'

end Views

theorem run_bind {α β : Type} {vs : List Val} {m : LCC.Mem} {f : α → Reader β} : ∀ {r : Reader α} {b : β} {X},
    (r.bind f).run vs m = some (b,X) → ∃ a Y Z, r.run vs m = some (a,Y) ∧ (f a).run vs m = some (b,Z)
  | .done a, b, X, h => ⟨a,[],X,rfl,h⟩
  | .fail, _, _, h => by cases h
  | .read i o k, b, X, h => by
    obtain ⟨x,c,Y,hb,hr,_⟩ := Reader.run_iff.mp h
    obtain ⟨a,Y,Z,h1,h2⟩ := run_bind hr
    exact ⟨a,_,Z,Reader.run_iff.mpr ⟨x,c,Y,hb,h1,rfl⟩,h2⟩

/-! ## Arguments -/

def argType : Arg → Typ
  | .int _ => .Tint
  | .long _ | .pointer => .Tlong
  | .float _ => .Tfloat
  | .single _ => .Tsingle

/-- Values of these types are not of a class of their own. -/
def classed (t : Typ) : Bool := t != .Tany32 && t != .Tany64

private theorem arg_type {v : Val} {t : Typ} {a : Arg} (h : Arg.of v = some a) (ht : Val.has_type v t) (hp : classed t = true) :
    argType a = t := by
  cases v <;> cases h <;> cases t <;> first | rfl | contradiction

theorem args_get : ∀ {vs : List Val} {as : List Arg}, vs.mapM Arg.of = some as → ∀ {i : Nat} {a}, as[i]? = some a →
    ∃ v, vs[i]? = some v ∧ Arg.of v = some a
  | [], _, h, i, a, ha => by cases h; simp at ha
  | v :: vs, _, h, i, a, ha => by
    rw [List.mapM_cons] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs,hxs,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    cases i with
    | zero => cases ha; exact ⟨v,rfl,hx⟩
    | succ i => exact args_get hxs ha

theorem args_types : ∀ {vs : List Val} {as : List Arg} {ts : List Typ}, vs.mapM Arg.of = some as →
    Val.has_type_list vs ts → ts.all classed = true → as.map argType = ts
  | [], _, ts, h, ht, _ => by
    cases h
    cases ts with
    | nil => rfl
    | cons => exact ht.elim
  | v :: vs, _, ts, h, ht, hp => by
    cases ts with
    | nil => exact ht.elim
    | cons t ts =>
      rw [List.all_cons, Bool.and_eq_true] at hp
      rw [List.mapM_cons] at h
      obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨xs,hxs,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact congr (congrArg _ (arg_type hx ht.1 hp.1)) (args_types hxs ht.2 hp.2)

/-- Numbers in the same word are equal, if they are of the same type. -/
theorem Seen.arg_same {seen seen' : Nat → Prop} {mm : Machine.Mem} {vs vs' : List Val} {ws ws' : List Word}
    {m m' : LCC.Mem} (h : Seen seen mm vs ws m) (h' : Seen seen' mm vs' ws' m') {as as' : List Arg}
    (ha : vs.mapM Arg.of = some as) (ha' : vs'.mapM Arg.of = some as') {i : Nat} (hi : Shared ws ws' i) {a a'}
    (hv : as[i]? = some a) (hv' : as'[i]? = some a') :
    match a, a' with
    | .int n, .int n' => n = n'
    | .long n, .long n' => n = n'
    | .float x, .float x' => x = x'
    | _, _ => True := by
  obtain ⟨w,hw,hw'⟩ := hi
  obtain ⟨v,hv,e⟩ := args_get ha hv
  obtain ⟨v',hv',e'⟩ := args_get ha' hv'
  have s := h.numbers _ (zip_mem hv hw)
  have s' := h'.numbers _ (zip_mem hv' hw')
  cases v <;> cases e <;> cases v' <;> cases e' <;> first
    | trivial
    | exact s.symm.trans s'
    | exact (Float.of_to_bits _).symm.trans ((congrArg Float.of_bits (s.symm.trans s')).trans (Float.of_to_bits _))

/-! ## Formats -/

section Convert
open LCC.Interp (PrintfConversion)

private theorem convert_int {c : PrintfConversion} {n s} (h : Console.convert c (.int n) = some s) :
    c.conversion ∈ ['d','i','u','o','x','X','c'] ∧ ["","h","hh"].contains c.length = true := by
  unfold Console.convert at h
  dsimp only at h
  split at h <;> first | contradiction | skip
  all_goals
    rename_i hc hn
    split at h <;> first | contradiction | skip
  all_goals rename_i hl
  all_goals simp_all

private theorem convert_long {c : PrintfConversion} {n s} (h : Console.convert c (.long n) = some s) :
    c.conversion ∈ ['d','i','u','o','x','X'] ∧ ["l","ll","j","z","t"].contains c.length = true := by
  unfold Console.convert at h
  dsimp only at h
  split at h <;> first | contradiction | skip
  all_goals
    rename_i hc hn
    split at h <;> first | contradiction | skip
  all_goals rename_i hl
  all_goals simp_all

private theorem convert_float {c : PrintfConversion} {x s} (h : Console.convert c (.float x) = some s) :
    c.conversion ∈ ['f','e','E','g','G','a'] := by
  unfold Console.convert at h
  dsimp only at h
  split at h <;> first | contradiction | skip
  all_goals simp_all

private theorem convert_single {c : PrintfConversion} {x s} (h : Console.convert c (.single x) = some s) : False := by
  unfold Console.convert at h
  dsimp only at h
  split at h <;> contradiction

/-- One conversion does not accept values of two types. -/
private theorem convert_type {c : PrintfConversion} {a a' s s'} (h : Console.convert c a = some s)
    (h' : Console.convert c a' = some s') : argType a = argType a' ∧ a ≠ .pointer ∧ a' ≠ .pointer ∧ c.conversion ≠ 's' := by
  have pointer {s} : ¬ Console.convert c .pointer = some s := by
    intro h
    unfold Console.convert at h
    dsimp only at h
    split at h <;> contradiction
  have length {l : String} (h : ["","h","hh"].contains l = true) (h' : ["l","ll","j","z","t"].contains l = true) : False := by
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h h'
    rcases h with rfl | rfl | rfl <;> revert h' <;> decide
  have other {x : Char} {xs ys : List Char} (h : x ∈ xs) (h' : x ∈ ys) (hd : ∀ y ∈ xs, y ∉ ys) : False := hd x h h'
  cases a with
  | pointer => exact (pointer h).elim
  | single => exact (convert_single h).elim
  | int =>
    have h := convert_int h
    have hs : c.conversion ≠ 's' := by intro e; rw [e] at h; exact absurd h.1 (by decide)
    cases a' with
    | pointer => exact (pointer h').elim
    | single => exact (convert_single h').elim
    | int => exact ⟨rfl,nofun,nofun,hs⟩
    | long => exact (length h.2 (convert_long h').2).elim
    | float => exact (other h.1 (convert_float h') (by decide)).elim
  | long =>
    have h := convert_long h
    have hs : c.conversion ≠ 's' := by intro e; rw [e] at h; exact absurd h.1 (by decide)
    cases a' with
    | pointer => exact (pointer h').elim
    | single => exact (convert_single h').elim
    | int => exact (length (convert_int h').2 h.2).elim
    | long => exact ⟨rfl,nofun,nofun,hs⟩
    | float => exact (other h.1 (convert_float h') (by decide)).elim
  | float =>
    have h := convert_float h
    have hs : c.conversion ≠ 's' := by intro e; rw [e] at h; exact absurd h (by decide)
    cases a' with
    | pointer => exact (pointer h').elim
    | single => exact (convert_single h').elim
    | int => exact (other h (convert_int h').1 (by decide)).elim
    | long => exact (other h (convert_long h').1 (by decide)).elim
    | float => exact ⟨rfl,nofun,nofun,hs⟩

/-- What a conversion does with an argument which it accepts. -/
private theorem format_value {vs : List Val} {m : LCC.Mem} {as : List Arg} {n i : Nat} {cs rest acc : List Char}
    {c : PrintfConversion} {r X} (hp : LCC.Interp.parse_printf_conversion cs = some (c,rest)) (hc : ¬ (c.conversion == '%') = true)
    (h : (Console.format as (n+1) i ('%' :: cs) acc).run vs m = some (r,X)) :
    ∃ a, as[i]? = some a ∧ (a = .pointer ∧ c.conversion = 's' ∧
      (∃ s Y Z, (match c.precision with
        | some n => Console.upTo i 0 n []
        | none => Console.string i 0 Console.limit []).run vs m = some (s,Y) ∧
        (Console.format as n (i+1) rest ((Console.field c (Console.ofBytes s)).reverse ++ acc)).run vs m = some (r,Z)) ∨
      ∃ s, Console.convert c a = some s ∧
        (Console.format as n (i+1) rest (s.toList.reverse ++ acc)).run vs m = some (r,X)) := by
  simp only [Console.format, hp] at h
  rw [if_neg hc] at h
  cases ha : as[i]? with
  | none => rw [ha] at h; cases h
  | some a =>
    rw [ha] at h
    refine ⟨a,rfl,?_⟩
    cases a with
    | pointer =>
      dsimp only at h
      split at h
      · next hs =>
        obtain ⟨s,Y,Z,h1,h2⟩ := run_bind h
        exact .inl ⟨rfl,beq_iff_eq.mp (Bool.and_eq_true _ _ ▸ hs).1,s,Y,Z,h1,h2⟩
      · cases h
    | _ =>
      right
      dsimp only at h
      split at h
      · cases h
      · next s hs => exact ⟨s,hs,h⟩

end Convert

/-- The arguments with this number are passed in the same way. -/
def SameClass (as as' : List Arg) (j : Nat) : Prop :=
  ∃ a a', as[j]? = some a ∧ as'[j]? = some a' ∧ floating (argType a) = floating (argType a')

section Same
variable {seen seen' : Nat → Prop} {mm : Machine.Mem} {vs vs' : List Val} {ws ws' : List Word} {m m' : LCC.Mem}
  {as as' : List Arg} (h : Seen seen mm vs ws m) (h' : Seen seen' mm vs' ws' m')
  (ha : vs.mapM Arg.of = some as) (ha' : vs'.mapM Arg.of = some as')
  (share : ∀ i, (∀ j ≤ i, SameClass as as' j) → Shared ws ws' i)
include h h' ha ha' share

theorem Seen.format_same : ∀ {n i : Nat} {cs acc : List Char} {r r' X X'}, (∀ j < i, SameClass as as' j) →
    (Console.format as n i cs acc).run vs m = some (r,X) → (Console.format as' n i cs acc).run vs' m' = some (r',X') →
    r = r' := by
  intro n
  induction n with
  | zero => intro i cs acc r r' X X' _ hr _; cases hr
  | succ n ih =>
    intro i cs acc r r' X X' before hr hr'
    cases cs with
    | nil => cases hr; cases hr'; rfl
    | cons c cs =>
      by_cases hc : c = '%'
      · subst hc
        cases hp : LCC.Interp.parse_printf_conversion cs with
        | none => simp only [Console.format, hp] at hr; cases hr
        | some x =>
          obtain ⟨c,rest⟩ := x
          by_cases hc : (c.conversion == '%') = true
          · simp only [Console.format, hp] at hr hr'
            rw [if_pos hc] at hr hr'
            exact ih before hr hr'
          · obtain ⟨a,hi,hr⟩ := format_value hp hc hr
            obtain ⟨a',hi',hr'⟩ := format_value hp hc hr'
            have extend (e : argType a = argType a') : ∀ j < i+1, SameClass as as' j := by
              intro j hj
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
              · exact before j hj
              · exact ⟨a,a',hi,hi',congrArg floating e⟩
            rcases hr with ⟨rfl,hs,s,Y,Z,h1,h2⟩ | ⟨s,h1,h2⟩ <;> rcases hr' with ⟨rfl,hs',s',Y',Z',h1',h2'⟩ | ⟨s',h1',h2'⟩
            · have shared := share i fun j hj => extend rfl j (Nat.lt_succ_of_le hj)
              have : s = s' := by
                cases hq : c.precision with
                | none => rw [hq] at h1 h1'; exact h.string_same h' shared h1 h1'
                | some k => rw [hq] at h1 h1'; exact h.upTo_same h' shared h1 h1'
              subst this
              exact ih (extend rfl) h2 h2'
            · exact ((convert_type h1' h1').2.2.2 hs).elim
            · exact ((convert_type h1 h1).2.2.2 hs').elim
            · obtain ⟨e,hn,hn',_⟩ := convert_type h1 h1'
              have shared := share i fun j hj => extend e j (Nat.lt_succ_of_le hj)
              have same := h.arg_same h' ha ha' shared hi hi'
              have : a = a' := by
                cases a <;> cases a' <;> first
                  | contradiction
                  | exact congrArg _ same
                  | exact (convert_single h1).elim
              subst this
              cases Option.some.inj (h1.symm.trans h1')
              exact ih (extend e) h2 h2'
      · have hf (as : List Arg) : Console.format as (n+1) i (c :: cs) acc = Console.format as n i cs (c :: acc) := by
          rw [Console.format]
          exact fun e => hc e
        rw [hf] at hr hr'
        exact ih before hr hr'

/-- One name gives one answer, if all arguments are of the same types.
    `printf` uses as many of them as the format wants. -/
theorem Seen.console_same {name : String} {sg sg' : Signature} (hres : sg.sig_res = sg'.sig_res)
    (htypes : name ≠ "printf" → as.map argType = as'.map argType) {r r' X X'}
    (hr : (Console.library name sg as).run vs m = some (r,X))
    (hr' : (Console.library name sg' as').run vs' m' = some (r',X')) : r = r' := by
  have result (n : Int) (o) : Console.answer sg n o = Console.answer sg' n o := by
    unfold Console.answer; rw [hres]
  have first {a a'} (hi : as[0]? = some a) (hi' : as'[0]? = some a') (e : argType a = argType a') : Shared ws ws' 0 :=
    share 0 fun j hj => by
      obtain rfl := Nat.le_zero.mp hj
      exact ⟨a,a',hi,hi',congrArg floating e⟩
  have types (hn : name ≠ "printf") : ∀ i, i < as.length → Shared ws ws' i := by
    intro i hi
    have e := htypes hn
    have hl : as.length = as'.length := by simpa using congrArg List.length e
    refine share i fun j hj => ⟨as[j]'(by omega),as'[j]'(by omega),List.getElem?_eq_getElem _,List.getElem?_eq_getElem _,?_⟩
    have := congrArg (·[j]?) e
    simp only [List.getElem?_map] at this
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    exact congrArg floating (Option.some.inj this)
  have value {a a' : Arg} {i : Nat} (hi : as[i]? = some a) (hi' : as'[i]? = some a') (hn : name ≠ "printf") :=
    h.arg_same h' ha ha' (types hn i (List.getElem?_eq_some_iff.mp hi).1) hi hi'
  unfold Console.library at hr
  split at hr
  · -- write
    next fd a =>
    unfold Console.library at hr'
    split at hr' <;> first | contradiction | skip
    next fd' a' _ =>
    cases show fd = fd' from value (i := 0) rfl rfl (by decide)
    have hn : ∀ x x', a.number = some x → a'.number = some x' → x = x' := by
      intro x x' hx hx'
      have hv := value (i := 2) rfl rfl (by decide)
      have ht := (List.cons.inj (List.cons.inj (List.cons.inj (htypes (by decide))).2).2).1
      cases a <;> cases hx <;> cases a' <;> cases hx' <;> first
        | contradiction
        | exact congrArg _ hv
    split at hr <;> first | cases hr | skip
    next x hx =>
    split at hr' <;> first | cases hr' | skip
    next x' hx' =>
    cases hn _ _ hx hx'
    split at hr <;> first | cases hr | skip
    next hc =>
    rw [if_pos hc] at hr'
    obtain ⟨cs,Y,Z,h1,h2⟩ := run_bind hr
    obtain ⟨cs',Y',Z',h1',h2'⟩ := run_bind hr'
    cases h.take_same h' (types (by decide) 1 (by simp)) h1 h1'
    cases h2; cases h2'
    exact result _ _
  · -- strlen
    unfold Console.library at hr'
    split at hr' <;> first | contradiction | skip
    obtain ⟨cs,Y,Z,h1,h2⟩ := run_bind hr
    obtain ⟨cs',Y',Z',h1',h2'⟩ := run_bind hr'
    cases h.string_same h' (first rfl rfl rfl) h1 h1'
    cases h2; cases h2'
    exact result _ _
  · -- puts
    unfold Console.library at hr'
    split at hr' <;> first | contradiction | skip
    obtain ⟨cs,Y,Z,h1,h2⟩ := run_bind hr
    obtain ⟨cs',Y',Z',h1',h2'⟩ := run_bind hr'
    cases h.string_same h' (first rfl rfl rfl) h1 h1'
    cases h2; cases h2'
    exact result _ _
  · -- putchar
    next n =>
    unfold Console.library at hr'
    split at hr' <;> first | contradiction | skip
    next n' _ =>
    cases show n = n' from value (i := 0) rfl rfl (by decide)
    cases hr; cases hr'
    exact result _ _
  · -- printf
    unfold Console.library at hr'
    split at hr' <;> first | contradiction | skip
    obtain ⟨cs,Y,Z,h1,h2⟩ := run_bind hr
    obtain ⟨cs',Y',Z',h1',h2'⟩ := run_bind hr'
    cases h.string_same h' (first rfl rfl rfl) h1 h1'
    obtain ⟨out,Y₁,Z₁,h3,h4⟩ := run_bind h2
    obtain ⟨out',Y₁',Z₁',h3',h4'⟩ := run_bind h2'
    cases h.format_same h' ha ha' share (fun j hj => by
      obtain rfl := Nat.lt_one_iff.mp hj
      exact ⟨.pointer,.pointer,rfl,rfl,rfl⟩) h3 h3'
    cases h4; cases h4'
    exact result _ _
  · cases hr

end Same

/-! ## The console functions of an image -/

/-- Entries belong to one name each. Only `printf` is called with several
    signatures, and these have the same result type. -/
def Consistent (L : Parts) : Prop := ∀ a name sg name' sg', L.gate a name sg → L.gate a name' sg' →
  name = name' ∧ sg.sig_res = sg'.sig_res ∧ (name = "printf" ∨ sg = sg') ∧ (proj_sig_args sg).all classed = true

/-- Arguments up to one that are passed in the same way are the same words. -/
theorem places_shared {as as' : List Arg} {sg sg' : Signature} (types : as.map argType = proj_sig_args sg)
    (types' : as'.map argType = proj_sig_args sg') {ps ps'} (hp : places sg = some ps) (hp' : places sg' = some ps')
    (s : State) : ∀ i, (∀ j ≤ i, SameClass as as' j) → Shared (ps.map (·.word s)) (ps'.map (·.word s)) i := by
  intro i hi
  obtain ⟨p,p',hp1,hp2,hw⟩ := places_alike (i := i) (ir := 0) (fr := 0) (ofs := 0) (ps := ps) (ps' := ps')
    (fun j hj => by
      obtain ⟨b,b',hb,hb',hf⟩ := hi j hj
      refine ⟨argType b,argType b',?_,?_,hf⟩
      · rw [← types, List.getElem?_map, hb]; rfl
      · rw [← types', List.getElem?_map, hb']; rfl) hp hp'
  exact ⟨p.word s,by rw [List.getElem?_map, hp1]; rfl,by rw [List.getElem?_map, hp2, hw]; rfl⟩

theorem console_coherent {L : Parts} (gates : ∀ a name sg, L.gate a name sg → a < 2^64) (hc : Consistent L) (D : Domain)
    (bias depth : Nat) (s₀ : State) : Coherent (Open.meaning Console.library) L D bias depth s₀ := by
  rintro s name sg v tr name' sg' v' tr' ⟨_,a,ps,vs,m,hg,hp,hr,ht,hs,hF⟩ ⟨_,a',ps',vs',m',hg',hp',hr',ht',hs',hF'⟩
  have : a = a' := by
    have e := hr.rip.symm.trans hr'.rip
    have h1 := gates _ _ _ hg
    have h2 := gates _ _ _ hg'
    have e := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at e
    omega
  subst this
  obtain ⟨rfl,hres,hn,hcl⟩ := hc _ _ _ _ _ hg hg'
  have hcl' := (hc _ _ _ _ _ hg' hg).2.2.2
  obtain ⟨⟨v₁,m₁,X⟩,hm,he⟩ := Option.map_eq_some_iff.mp hF
  obtain ⟨⟨v₂,m₂,X'⟩,hm',he'⟩ := Option.map_eq_some_iff.mp hF'
  cases he; cases he'
  obtain ⟨as,r,Y,has,hrun,_,rfl,_,rfl⟩ := Library.model_iff.mp hm
  obtain ⟨as',r',Y',has',hrun',_,rfl,_,rfl⟩ := Library.model_iff.mp hm'
  have types := args_types has ht hcl
  have types' := args_types has' ht' hcl'
  have share := places_shared types types' hp hp' s
  have e := hs.console_same hs' has has' share hres
    (fun hne => by
      rcases hn with hn | rfl
      · exact absurd hn hne
      · exact types.trans types'.symm) hrun hrun'
  subst e
  refine ⟨rfl,?_⟩
  simp only [events_append, Reader.run_events _ hrun, Reader.run_events _ hrun']

/-- Decide consistency from the imports of an image. -/
def consistent (xs : List Calls.Import) : Bool := xs.all fun x =>
  !managing x.name && decide (x.addr < 2^64) && (proj_sig_args x.sig).all classed && xs.all fun y => !decide (x.addr = y.addr) ||
    decide (x.name = y.name ∧ x.sig.sig_res = y.sig.sig_res ∧ (x.name = "printf" ∨ x.sig = y.sig))

theorem consistent_sound {u : Image} (h : consistent u.imports = true) :
    (∀ a name sg, u.parts.gate a name sg → managing name = false) ∧
      (∀ a name sg, u.parts.gate a name sg → a < 2^64) ∧ Consistent u.parts := by
  have one {x} (hx : u.Import x) := List.all_eq_true.mp h x (Image.mem_imports.mpr hx)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at one
  refine ⟨?_,?_,?_⟩
  · rintro _ _ _ ⟨x,hx,_,rfl,rfl,rfl⟩
    exact (one hx).1.1.1
  · rintro _ _ _ ⟨x,hx,_,rfl,rfl,rfl⟩
    exact (one hx).1.1.2
  · rintro _ _ _ _ _ ⟨x,hx,_,rfl,rfl,rfl⟩ ⟨y,hy,_,ha,rfl,rfl⟩
    have := List.all_eq_true.mp (one hx).2 y (Image.mem_imports.mpr hy)
    simp only [ha, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact ⟨this.1,this.2.1,this.2.2,(one hx).1.2⟩

/-- Functions which own no memory. -/
def Domain.none : Domain := ⟨fun _ => False,fun _ _ => True,fun _ _ _ _ h => h⟩

theorem Domain.none_fits {L : Parts} {bias depth : Nat} {s : State} (h : (s.regs rsp).toNat % 16 = 8) :
    Domain.none.Fits L bias depth s :=
  ⟨trivial,fun _ h => h.elim,fun _ _ _ h => h.elim,fun _ h => h.elim,h⟩

/-- The bytes do run, for every caller with an aligned stack: console
    functions exist that obey the contract. -/
theorem Answers.console {u : Image} {depth pcs tr n} (h : Answers (Open.meaning Console.library) u.parts depth pcs tr n)
    (hi : consistent u.imports = true) {bias s} (caller : Caller u.parts bias depth s)
    (aligned : (s.regs rsp).toNat % 16 = 8) (flags : Nat → Flags) :
    ∃ call, Obeys (Open.meaning Console.library) u.parts Domain.none bias depth s call ∧ ∃ t,
      Exec (u.parts.Gate bias) (Popped s) (fun i => ⟨flags i,call⟩) s (loaded bias pcs) tr t ∧
        Returned (u.parts.Owned bias) n depth s t := by
  obtain ⟨plain,gates,hc⟩ := consistent_sound hi
  obtain ⟨call,hcall⟩ := (console_coherent gates hc Domain.none bias depth s).obeys plain
  obtain ⟨t,ht,hr⟩ := h.always (fun a sg hg => nomatch plain _ _ _ hg) caller (Domain.none_fits aligned)
    (choices := fun i => ⟨flags i,call⟩) fun _ => hcall
  refine ⟨call,hcall,t,ht,?_⟩
  have : (fun a => u.parts.Owned bias a ∨ Domain.none.owns a) = u.parts.Owned bias :=
    funext fun a => propext ⟨fun h => h.elim id False.elim,.inl⟩
  rw [← this]
  exact hr

end LCC.Binary.Calls
