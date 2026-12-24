/- `memcpy`, `strcpy` and the other functions of the library which write
   memory obey the contract as machine functions: words and bytes alone fix
   what they write and return. So an accepted image which calls them does
   run. -/
import LCC.X86.Binary.Calls.Allocator
import LCC.Cparser.ObjectString

namespace LCC.Binary.Calls

open Asm AsmexpandProof
open AsmexpandProof.Open (Meaning Place places outcome)
open LCC.Cparser.CSemantics.Objects

/-! ## From one effect to a function -/

/-- The word for a result. -/
def given (ws : List Word) : Result → Word
  | .number v => shown v
  | .pointer i o => reach ws i o

theorem given_returns (ws : List Word) (r : Result) : Returns ws r (given ws r) := by
  cases r with
  | number v =>
    have := shows_shown v
    cases v <;> trivial
  | pointer => rfl

theorem pour_outside {visible : Nat → Prop} {ws : List Word} {a : Nat} (ha : ¬ visible a) : ∀ {writes : Writes} {mm : Machine.Mem},
    Covered visible ws writes → pour ws writes mm a = mm a
  | [], _, _ => rfl
  | w :: writes, mm, h => by
    rw [pour, pour_outside ha fun u hu => h u (.tail _ hu)]
    refine write_other (Decidable.byContradiction fun hc => ?_)
    have hw := h w (.head _)
    have len : (poured ws mm w.2.2).length = match w.2.2 with | .bytes xs => xs.length | .copy _ _ n => n := by
      cases w.2.2 with
      | bytes xs => exact List.length_map ..
      | copy i o n => unfold poured Machine.fetch; rw [List.length_map, List.length_range]
    rw [len] at hc
    cases hp : w.2.2 with
    | bytes xs =>
      rw [hp] at hw hc
      dsimp only at hw hc
      have := hw (a - (reach ws w.1 w.2.1).toNat) (by omega)
      rw [show (reach ws w.1 w.2.1).toNat + (a - (reach ws w.1 w.2.1).toNat) = a by omega] at this
      exact ha this
    | copy i o n =>
      rw [hp] at hw hc
      dsimp only at hw hc
      have := (hw (a - (reach ws w.1 w.2.1).toNat) (by omega)).1
      rw [show (reach ws w.1 w.2.1).toNat + (a - (reach ws w.1 w.2.1).toNat) = a by omega] at this
      exact ha this

/-- What the contract asks for in a machine state: a word, a memory and
    events. -/
def Wanted (W : Writer) (L : Parts) (D : Domain) (bias depth : Nat) (s₀ s : State) (x : Word) (mm : Machine.Mem)
    (tr : Trace) : Prop :=
  ∃ H a name sg ps vs m as e X, L.gate a name sg ∧ places sg = some ps ∧ Granted D bias depth s₀ H s a sg ∧
    Val.has_type_list vs (proj_sig_args sg) ∧ Seen (Visible L bias s₀ H s) s.mem vs (ps.map (·.word s)) m ∧
    vs.mapM Arg.of = some as ∧ (W name sg as).run vs m = some (e,X) ∧
    x = given (ps.map (·.word s)) e.value ∧ mm = pour (ps.map (·.word s)) e.writes s.mem ∧ tr = events e.log

theorem Wanted.obeys {W : Writer} {L : Parts} {D : Domain} {bias depth : Nat} {s₀ : State}
    (h : ∀ s x mm tr x' mm' tr', Wanted W L D bias depth s₀ s x mm tr → Wanted W L D bias depth s₀ s x' mm' tr' →
      x = x' ∧ mm = mm' ∧ tr = tr') (fits : D.Fits L bias depth s₀)
    (plain : ∀ a name sg, L.gate a name sg → managing name = false) :
    ∃ call, Obeys (.writes W) L D bias depth s₀ call := by
  classical
  let some' (s : State) := ∃ x : Word × Machine.Mem × Trace, Wanted W L D bias depth s₀ s x.1 x.2.1 x.2.2
  refine ⟨fun s => if h : some' s then (answered (.Vlong h.choose.1) { s with mem := h.choose.2.1 },h.choose.2.2) else (s,E0),
    fun _ e => (nomatch e),?_,fun a sg hg => (nomatch plain _ _ _ hg),fun a sg hg => (nomatch plain _ _ _ hg)⟩
  intro W' e a name sg ps hg _ hp H s granted vs m as eff X v ht hs has hr _ covered
  cases e
  have asked : Wanted W L D bias depth s₀ s _ _ _ := ⟨H,a,name,sg,ps,vs,m,as,eff,X,hg,hp,granted,ht,hs,has,hr,rfl,rfl,rfl⟩
  have he : some' s := ⟨(_,_,_),asked⟩
  obtain ⟨hx,hmm,htr⟩ := h _ _ _ _ _ _ _ he.choose_spec asked
  rw [dif_pos he, hx, hmm, htr]
  have ready : D.ready H (pour (ps.map (·.word s)) eff.writes s.mem) := by
    refine D.only _ _ _ (fun y hy hn => pour_outside ?_ covered) granted.ready
    rintro (⟨h1,h2⟩ | h1 | h1)
    · have := fits.stack y hy
      have := granted.low
      omega
    · exact fits.data y hy h1
    · exact hn h1
  have ans := answered_answers (depth := depth) (s₀ := s₀) (s := { s with mem := pour (ps.map (·.word s)) eff.writes s.mem })
    sg (.Vlong (given (ps.map (·.word s)) eff.value)) ready
  refine ⟨⟨ans.back,?_,ans.ready⟩,rfl⟩
  rw [show result sg _ = _ from ans.value]
  exact given_returns _ _

/-! ## Two views of the same words and bytes -/

theorem Seen.run_same {seen seen' : Nat → Prop} {mm : Machine.Mem} {vs vs' : List Val} {ws : List Word} {m m' : LCC.Mem}
    (h : Seen seen mm vs ws m) (h' : Seen seen' mm vs' ws m') {α : Type} : ∀ {r : Reader α} {a a' X X'},
    r.run vs m = some (a,X) → r.run vs' m' = some (a',X') → a = a'
  | .done _, _, _, _, _, hr, hr' => by cases hr; cases hr'; rfl
  | .fail, _, _, _, _, hr, _ => by cases hr
  | .read i o k, a, a', X, X', hr, hr' => by
    obtain ⟨x,c,Y,hb,hr,_⟩ := Reader.run_iff.mp hr
    obtain ⟨x',c',Y',hb',hr',_⟩ := Reader.run_iff.mp hr'
    obtain ⟨b,p,hv,_⟩ := Reader.byte_iff.mp hb
    have hi := (List.getElem?_eq_some_iff.mp hv).1
    rw [h.length] at hi
    cases h.byte_same h' ⟨_,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi⟩ hb hb'
    exact Seen.run_same h h' hr hr'

/-- Two views of one argument. -/
def Twin (a a' : Arg) : Prop :=
  a = a' ∨ (a = .pointer ∧ ∃ n, a' = .long n) ∨ ((∃ n, a = .long n) ∧ a' = .pointer) ∨ ∃ x x', a = .single x ∧ a' = .single x'

theorem Twin.of {a a' : Arg} (v : match a, a' with
    | .int n, .int n' => n = n'
    | .long n, .long n' => n = n'
    | .float x, .float x' => x = x'
    | _, _ => True) (t : argType a = argType a') : Twin a a' := by
  cases a <;> cases a' <;> first
    | exact .inl rfl
    | exact .inl (congrArg _ v)
    | exact .inr (.inl ⟨rfl,_,rfl⟩)
    | exact .inr (.inr (.inl ⟨⟨_,rfl⟩,rfl⟩))
    | exact .inr (.inr (.inr ⟨_,_,rfl,rfl⟩))
    | cases t

/-- Functions with extra arguments, with the number of those before. The
    format of `printf` alone tells enough. A run cannot call `fprintf`: it
    has no meaning, but an image may have calls which are not reached. -/
def extra : String → Option Nat
  | "printf" => some 0
  | "fprintf" => some 2
  | "sprintf" => some 2
  | "snprintf" => some 3
  | _ => none

section Same
variable {seen seen' : Nat → Prop} {mm : Machine.Mem} {vs vs' : List Val} {ws ws' : List Word} {m m' : LCC.Mem}
  {as as' : List Arg} (h : Seen seen mm vs ws m) (h' : Seen seen' mm vs' ws' m')
  (ha : vs.mapM Arg.of = some as) (ha' : vs'.mapM Arg.of = some as')
include h h' ha ha'

/-- The arguments of one call, seen twice. -/
theorem Seen.twins (hw : ws = ws') (types : as.map argType = as'.map argType) :
    as.length = as'.length ∧ ∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → Twin a a' := by
  subst hw
  have hl : as.length = as'.length := by simpa using congrArg List.length types
  refine ⟨hl,fun i a a' hi hi' => ?_⟩
  have t : argType a = argType a' := by
    have := congrArg (·[i]?) types
    simp only [List.getElem?_map, hi, hi'] at this
    exact Option.some.inj this
  obtain ⟨v,hv,_⟩ := args_get ha hi
  have hlt := (List.getElem?_eq_some_iff.mp hv).1
  rw [h.length] at hlt
  have same := h.arg_same h' ha ha' ⟨_,List.getElem?_eq_getElem hlt,List.getElem?_eq_getElem hlt⟩ hi hi'
  refine .of ?_ t
  cases a <;> cases a' <;> exact same

end Same

theorem twins1 {a : Arg} {as' : List Arg} (h : [a].length = as'.length ∧ ∀ (i : Nat) x x', [a][i]? = some x → as'[i]? = some x' → Twin x x') :
    ∃ a', as' = [a'] ∧ Twin a a' := by
  match as', h with
  | [a'], h => exact ⟨a',rfl,h.2 0 _ _ rfl rfl⟩

theorem twins2 {a b : Arg} {as' : List Arg} (h : [a,b].length = as'.length ∧ ∀ (i : Nat) x x', [a,b][i]? = some x → as'[i]? = some x' → Twin x x') :
    ∃ a' b', as' = [a',b'] ∧ Twin a a' ∧ Twin b b' := by
  match as', h with
  | [a',b'], h => exact ⟨a',b',rfl,h.2 0 _ _ rfl rfl,h.2 1 _ _ rfl rfl⟩

theorem twins3 {a b c : Arg} {as' : List Arg} (h : [a,b,c].length = as'.length ∧ ∀ (i : Nat) x x', [a,b,c][i]? = some x → as'[i]? = some x' → Twin x x') :
    ∃ a' b' c', as' = [a',b',c'] ∧ Twin a a' ∧ Twin b b' ∧ Twin c c' := by
  match as', h with
  | [a',b',c'], h => exact ⟨a',b',c',rfl,h.2 0 _ _ rfl rfl,h.2 1 _ _ rfl rfl,h.2 2 _ _ rfl rfl⟩

/-- The cases of a twin where the function has a meaning twice. -/
local macro "split_twin" t:ident hr:ident hr':ident : tactic => `(tactic|
  (rcases $t:ident with e | ⟨e,_,e'⟩ | ⟨⟨_,e⟩,e'⟩ | ⟨_,_,e,e'⟩ <;> first
    | (cases e; done)
    | (subst e; subst e'; cases $hr:ident; done)
    | (subst e; subst e'; cases $hr':ident; done)
    | (cases e'; cases $hr':ident; done)
    | (cases e; cases e'; cases $hr:ident; done)
    | subst e))

/-- Functions with extra arguments start with these. -/
theorem fixed2 {rest as' : List Arg} (h : ((.pointer :: .pointer :: rest : List Arg).map argType).take 2 = (as'.map argType).take 2) :
    ∃ a' b' rest', as' = a' :: b' :: rest' ∧ argType .pointer = argType a' ∧ argType .pointer = argType b' := by
  match as', h with
  | [], h => exact nomatch h
  | [_], h => exact nomatch (List.cons.inj h).2
  | a' :: b' :: rest', h => exact ⟨a',b',rest',rfl,(List.cons.inj h).1,(List.cons.inj (List.cons.inj h).2).1⟩

theorem fixed3 {n : Arg} {rest as' : List Arg} (h : ((.pointer :: n :: .pointer :: rest : List Arg).map argType).take 3 = (as'.map argType).take 3) :
    ∃ a' n' b' rest', as' = a' :: n' :: b' :: rest' ∧ argType .pointer = argType a' ∧ argType n = argType n' ∧ argType .pointer = argType b' := by
  match as', h with
  | [], h => exact nomatch h
  | [_], h => exact nomatch (List.cons.inj h).2
  | [_,_], h => exact nomatch (List.cons.inj (List.cons.inj h).2).2
  | a' :: n' :: b' :: rest', h => exact ⟨a',n',b',rest',rfl,(List.cons.inj h).1,(List.cons.inj (List.cons.inj h).2).1,
      (List.cons.inj (List.cons.inj (List.cons.inj h).2).2).1⟩

theorem long_or_pointer {a : Arg} (h : argType .pointer = argType a) : a = .pointer ∨ ∃ n, a = .long n := by
  cases a <;> first
    | exact .inl rfl
    | exact .inr ⟨_,rfl⟩
    | cases h

theorem sprintf_eq (sg : Signature) (rest : List Arg) : Strings.console "sprintf" sg (.pointer :: .pointer :: rest) =
    (Strings.text 1).bind fun f => (Console.format (.pointer :: .pointer :: rest) (f.length + 1) 2 (Console.ofBytes f) []).bind fun out =>
      .done { Strings.number sg out.length with writes := [(0, 0, Strings.closed (Console.bytesOf (String.ofList out)))] } := rfl

theorem snprintf_eq (sg : Signature) (n : Arg) (rest : List Arg) : Strings.console "snprintf" sg (.pointer :: n :: .pointer :: rest) =
    match Strings.size n with
    | some k => (Strings.text 2).bind fun f => (Console.format (.pointer :: n :: .pointer :: rest) (f.length + 1) 3 (Console.ofBytes f) []).bind fun out =>
        .done { Strings.number sg out.length with writes := if k = 0 then [] else
          [(0, 0, Strings.closed (Console.bytesOf (String.ofList (out.take (k - 1)))))] }
    | none => .fail := rfl

theorem number_same {sg sg' : Signature} (h : sg.sig_res = sg'.sig_res) (n : Int) : Strings.number sg n = Strings.number sg' n := by
  unfold Strings.number Console.answer
  rw [h]

theorem pour_first {ws ws' : List Word} {i : Nat} (h : Shared ws ws' i) (xs : List Byte) (mm : Machine.Mem) :
    pour ws [(i,0,.bytes xs)] mm = pour ws' [(i,0,.bytes xs)] mm := by
  obtain ⟨w,h1,h2⟩ := h
  have e : reach ws i 0 = reach ws' i 0 := by
    unfold reach
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h1, h2]
  unfold pour pour poured
  dsimp only
  rw [e]

section Main
variable {seen seen' : Nat → Prop} {mm : Machine.Mem} {vs vs' : List Val} {ws ws' : List Word} {m m' : LCC.Mem}
  {as as' : List Arg} (h : Seen seen mm vs ws m) (h' : Seen seen' mm vs' ws' m')
  (ha : vs.mapM Arg.of = some as) (ha' : vs'.mapM Arg.of = some as')
  (share : ∀ i, (∀ j ≤ i, SameClass as as' j) → Shared ws ws' i)
include h h' ha ha' share

/-- One call has one effect, also on the machine. -/
theorem Seen.strings_same {name : String} {sg sg' : Signature}
    (kind : (sg = sg' ∧ ws = ws' ∧ as.map argType = as'.map argType) ∨ ∃ k, extra name = some k ∧ sg.sig_res = sg'.sig_res ∧
      (as.map argType).take k = (as'.map argType).take k) {e e' X X'}
    (hr : (Strings.console name sg as).run vs m = some (e,X))
    (hr' : (Strings.console name sg' as').run vs' m' = some (e',X')) :
    e = e' ∧ given ws e.value = given ws' e.value ∧ ∀ mm, pour ws e.writes mm = pour ws' e.writes mm := by
  have whole (hw : ws = ws') (he : e = e') :
      e = e' ∧ given ws e.value = given ws' e.value ∧ ∀ mm, pour ws e.writes mm = pour ws' e.writes mm := by
    subst hw; exact ⟨he,rfl,fun _ => rfl⟩
  unfold Strings.console Strings.writer at hr
  split at hr
  all_goals try (
    rcases kind with ⟨rfl,hw,types⟩ | ⟨k,hk,_⟩
    rotate_left
    · cases hk
    refine whole hw ?_
    first
    | obtain ⟨a',rfl,t1⟩ := twins1 (h.twins h' ha ha' hw types)
      split_twin t1 hr hr'
    | obtain ⟨a',b',rfl,t1,t2⟩ := twins2 (h.twins h' ha ha' hw types)
      split_twin t1 hr hr'
      split_twin t2 hr hr'
    | obtain ⟨a',b',c',rfl,t1,t2,t3⟩ := twins3 (h.twins h' ha ha' hw types)
      split_twin t1 hr hr'
      split_twin t2 hr hr'
      split_twin t3 hr hr'
    subst hw
    exact h.run_same h' hr hr')
  · -- sprintf
    next rest =>
    obtain ⟨hres,hk⟩ : sg.sig_res = sg'.sig_res ∧ ((.pointer :: .pointer :: rest : List Arg).map argType).take 2 = (as'.map argType).take 2 := by
      rcases kind with ⟨rfl,_,types⟩ | ⟨k,hk,hres,types⟩
      · exact ⟨rfl,congrArg _ types⟩
      · cases hk; exact ⟨hres,types⟩
    obtain ⟨a',b',rest',rfl,t1,t2⟩ := fixed2 hk
    rcases long_or_pointer t1 with rfl | ⟨_,rfl⟩ <;> rcases long_or_pointer t2 with rfl | ⟨_,rfl⟩
    rotate_left
    · cases hr'
    · cases hr'
    · cases hr'
    have class2 : ∀ j < 2, SameClass (.pointer :: .pointer :: rest) (.pointer :: .pointer :: rest') j := fun j hj => by
      match j, hj with
      | 0, _ | 1, _ => exact ⟨.pointer,.pointer,rfl,rfl,rfl⟩
    rw [sprintf_eq] at hr'
    obtain ⟨f,Y,Z,h1,h2⟩ := run_bind hr
    obtain ⟨f',Y',Z',h1',h2'⟩ := run_bind hr'
    cases h.string_same h' (share 1 fun j hj => class2 j (Nat.lt_succ_of_le hj)) h1 h1'
    obtain ⟨out,Y₁,Z₁,h3,h4⟩ := run_bind h2
    obtain ⟨out',Y₁',Z₁',h3',h4'⟩ := run_bind h2'
    cases h.format_same h' ha ha' share class2 h3 h3'
    cases h4; cases h4'
    have first := share 0 fun j hj => class2 j (Nat.lt_succ_of_le (Nat.le_trans hj (Nat.zero_le _)))
    rw [number_same hres]
    exact ⟨rfl,rfl,pour_first first _⟩
  · -- snprintf
    next n rest =>
    obtain ⟨hres,hk⟩ : sg.sig_res = sg'.sig_res ∧ ((.pointer :: n :: .pointer :: rest : List Arg).map argType).take 3 = (as'.map argType).take 3 := by
      rcases kind with ⟨rfl,_,types⟩ | ⟨k,hk,hres,types⟩
      · exact ⟨rfl,congrArg _ types⟩
      · cases hk; exact ⟨hres,types⟩
    obtain ⟨a',n',b',rest',rfl,t1,tn,t2⟩ := fixed3 hk
    rcases long_or_pointer t1 with rfl | ⟨_,rfl⟩ <;> rcases long_or_pointer t2 with rfl | ⟨_,rfl⟩
    rotate_left
    · cases hr'
    · cases hr'
    · cases hr'
    have class3 : ∀ j < 3, SameClass (.pointer :: n :: .pointer :: rest) (.pointer :: n' :: .pointer :: rest') j := fun j hj => by
      match j, hj with
      | 0, _ | 2, _ => exact ⟨.pointer,.pointer,rfl,rfl,rfl⟩
      | 1, _ => exact ⟨n,n',rfl,rfl,congrArg floating tn⟩
    rw [snprintf_eq] at hr'
    have same := h.arg_same h' ha ha' (share 1 fun j hj => class3 j (by omega)) (i := 1) rfl rfl
    split at hr
    rotate_left
    · cases hr
    next k size =>
    split at hr'
    rotate_left
    · cases hr'
    next k' size' =>
    obtain rfl : n = n' := by
      cases n <;> cases n' <;> first
        | exact congrArg _ same
        | (cases tn; done)
        | (cases size; done)
        | (cases size'; done)
    cases Option.some.inj (size.symm.trans size')
    obtain ⟨f,Y,Z,h1,h2⟩ := run_bind hr
    obtain ⟨f',Y',Z',h1',h2'⟩ := run_bind hr'
    cases h.string_same h' (share 2 fun j hj => class3 j (Nat.lt_succ_of_le hj)) h1 h1'
    obtain ⟨out,Y₁,Z₁,h3,h4⟩ := run_bind h2
    obtain ⟨out',Y₁',Z₁',h3',h4'⟩ := run_bind h2'
    cases h.format_same h' ha ha' share class3 h3 h3'
    cases h4; cases h4'
    have first := share 0 fun j hj => class3 j (by omega)
    rw [number_same hres]
    refine ⟨rfl,rfl,fun mm => ?_⟩
    dsimp only
    split
    · rfl
    · exact pour_first first _ mm
  · -- Functions of the console.
    obtain ⟨a,Y,Z,h1,h2⟩ := run_bind hr
    have go (hr' : (Library.writer Console.library name sg' as').run vs' m' = some (e',X')) (hn : name ≠ "printf" → extra name = none) :
        e = e' ∧ given ws e.value = given ws' e.value ∧ ∀ mm, pour ws e.writes mm = pour ws' e.writes mm := by
      obtain ⟨a',Y',Z',h1',h2'⟩ := run_bind hr'
      have hres : sg.sig_res = sg'.sig_res := kind.elim (fun h => h.1 ▸ rfl) fun ⟨_,_,h,_⟩ => h
      cases h.console_same h' ha ha' share hres (fun hne => kind.elim (·.2.2) fun ⟨_,hk,_⟩ => nomatch (hn hne).symm.trans hk) h1 h1'
      cases h2; cases h2'
      exact ⟨rfl,rfl,fun _ => rfl⟩
    unfold Console.library at h1
    split at h1
    rotate_right
    · cases h1
    all_goals exact go hr' (by first | exact fun _ => rfl | exact fun h => (h rfl).elim)

end Main

/-! ## The functions of an image -/

/-- Entries belong to one function each. Only those with extra arguments are
    called with several signatures. -/
def Composed (L : Parts) : Prop := ∀ a name sg name' sg', L.gate a name sg → L.gate a name' sg' →
  name = name' ∧ (sg = sg' ∨ ∃ k, extra name = some k ∧ sg.sig_res = sg'.sig_res ∧
    (proj_sig_args sg).take k = (proj_sig_args sg').take k) ∧ (proj_sig_args sg).all classed = true

theorem strings_wanted {L : Parts} (gates : ∀ a name sg, L.gate a name sg → a < 2^64) (hc : Composed L) (D : Domain)
    (bias depth : Nat) (s₀ s : State) (x : Word) (mm : Machine.Mem) (tr : Trace) (x' : Word) (mm' : Machine.Mem) (tr' : Trace)
    (h : Wanted Strings.console L D bias depth s₀ s x mm tr) (h' : Wanted Strings.console L D bias depth s₀ s x' mm' tr') :
    x = x' ∧ mm = mm' ∧ tr = tr' := by
  obtain ⟨_,a,name,sg,ps,vs,m,as,e,X,hg,hp,hr,ht,hs,has,hrun,rfl,rfl,rfl⟩ := h
  obtain ⟨_,a',name',sg',ps',vs',m',as',e',X',hg',hp',hr',ht',hs',has',hrun',rfl,rfl,rfl⟩ := h'
  have : a = a' := by
    have e := hr.rip.symm.trans hr'.rip
    have h1 := gates _ _ _ hg
    have h2 := gates _ _ _ hg'
    have e := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at e
    omega
  subst this
  obtain ⟨rfl,hn,hcl⟩ := hc _ _ _ _ _ hg hg'
  have hcl' := (hc _ _ _ _ _ hg' hg).2.2
  have types := args_types has ht hcl
  have types' := args_types has' ht' hcl'
  obtain ⟨rfl,h1,h2⟩ := hs.strings_same hs' has has' (places_shared types types' hp hp' s) (by
    rcases hn with rfl | ⟨k,hk,hres,ht⟩
    · cases hp.symm.trans hp'
      exact .inl ⟨rfl,rfl,types.trans types'.symm⟩
    · exact .inr ⟨k,hk,hres,by rw [types, types']; exact ht⟩) hrun hrun'
  exact ⟨h1,h2 _,rfl⟩

/-- Decide this from the imports of an image. -/
def composable (xs : List Calls.Import) : Bool := xs.all fun x =>
  decide (x.addr < 2^64) && (proj_sig_args x.sig).all classed && xs.all fun y => !decide (x.addr = y.addr) ||
    decide (x.name = y.name) && (decide (x.sig = y.sig) || match extra x.name with
      | some k => decide (x.sig.sig_res = y.sig.sig_res ∧ (proj_sig_args x.sig).take k = (proj_sig_args y.sig).take k)
      | none => false)

theorem composable_sound {u : Image} (h : composable u.imports = true) :
    (∀ a name sg, u.parts.gate a name sg → a < 2^64) ∧ Composed u.parts := by
  have one {x} (hx : u.Import x) := List.all_eq_true.mp h x (Image.mem_imports.mpr hx)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at one
  refine ⟨?_,?_⟩
  · rintro _ _ _ ⟨x,hx,_,rfl,rfl,rfl⟩
    exact (one hx).1.1
  · rintro _ _ _ _ _ ⟨x,hx,_,rfl,rfl,rfl⟩ ⟨y,hy,_,ha,rfl,rfl⟩
    have := List.all_eq_true.mp (one hx).2 y (Image.mem_imports.mpr hy)
    simp only [ha, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    refine ⟨this.1,this.2.imp_right fun h => ?_,(one hx).1.2⟩
    split at h
    · next k hk => exact ⟨k,hk,of_decide_eq_true h⟩
    · exact nomatch h

/-- **An accepted image which calls functions that write memory does run**,
    for every caller with an aligned stack and every arena: functions exist
    that obey the contract, and with them the bytes return, unless the arena
    was too small for a call of `malloc`. -/
theorem Answers.strings {u : Image} {depth pcs tr n} (h : Answers (.writes Strings.console) u.parts depth pcs tr n)
    (hi : composable u.imports = true) {bias s} (caller : Caller u.parts bias depth s)
    (aligned : (s.regs rsp).toNat % 16 = 8) {A N : Nat} (new : Arena u.parts bias depth A N s) (flags : Nat → Flags) :
    ∃ call, Obeys (.writes Strings.console) u.parts (arena A N) bias depth s call ∧ ((∃ t,
      Exec (u.parts.Gate bias) (Popped s) (fun i => ⟨flags i,call⟩) s (loaded bias pcs) tr t ∧
        Returned (fun a => u.parts.Owned bias a ∨ A ≤ a ∧ a < A + N) n depth s t) ∨
      Starved u.parts bias (Popped s) (fun i => ⟨flags i,call⟩) s (loaded bias pcs) tr) := by
  obtain ⟨gates,hc⟩ := composable_sound hi
  have fits := new.fits aligned
  obtain ⟨_,ho⟩ := Wanted.obeys (L := u.parts.plain) (strings_wanted (L := u.parts.plain) (fun a name sg hg => gates a name sg hg.1)
    (fun a name sg name' sg' h h' => hc a name sg name' sg' h.1 h'.1) (arena A N) bias depth s)
    ⟨fits.ready,fits.stack,fits.code,fits.data,fits.aligned⟩ fun _ _ _ hg => hg.2
  obtain ⟨call,hcall⟩ := ho.manages gates (fun _ _ _ _ _ h h' => (hc _ _ _ _ _ h h').1) new.high new.positive
  exact ⟨call,hcall,h bias s caller (arena A N) fits (fun i => ⟨flags i,call⟩) fun _ => hcall⟩

end LCC.Binary.Calls
