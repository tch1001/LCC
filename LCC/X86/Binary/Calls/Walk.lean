/- The whole execution. The instruction addresses visited by the machine
   are a function of the visited Asm states alone, so every compatible
   caller and every choice of undefined flags gives the same trace. -/
import LCC.X86.Binary.Calls.Jump

namespace LCC.Binary.Calls

open Asm AsmexpandProof

/-- Link-time addresses of the machine instructions at one Asm state. -/
def addresses (T : List Fn) (st : Asm.State) : List Nat :=
  match site T st with
  | some (f,k) => ((f.lines[k]?).map fun l => l.emits.map (f.addr + ·)).getD []
  | none => []

/-- The trace belonging to a list of visited Asm states. -/
def trace (T : List Fn) (sts : List Asm.State) : List Nat := sts.flatMap (addresses T)

/-- Link-time addresses after loading. -/
def loaded (bias : Nat) (pcs : List Nat) : List Word := pcs.map fun p => BitVec.ofNat 64 (bias + p)

theorem loaded_append {bias xs ys} : loaded bias (xs ++ ys) = loaded bias xs ++ loaded bias ys :=
  List.map_append

theorem Facts.site {E : Env} {ge : genv} (good : E.Good ge) {rs m s f k pc A e cs}
    (h : Facts E rs m s f k pc A e cs) (hk : k < 2^64) : site E.table (.State rs m) = some (f,k) := by
  unfold Calls.site
  dsimp only
  rw [h.pc]
  dsimp only
  have hp : decide (f.block = f.block) = true := decide_eq_true rfl
  cases hg : E.table.find? fun g => decide (g.block = f.block) with
  | none => exact absurd hp (List.find?_eq_none.mp hg f h.table)
  | some g =>
    have hb : decide (g.block = f.block) = true :=
      List.find?_some (p := fun g : Fn => decide (g.block = f.block)) hg
    have hb := of_decide_eq_true hb
    have := good.distinct g (List.mem_of_find?_eq_some hg) f h.table hb
    subst this
    simp only [Option.map_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

theorem Env.at_loaded (E : Env) (f : Fn) (emits : List Nat) :
    (emits.map fun p : Nat => E.at f p) = loaded E.bias (emits.map (f.addr + ·)) := by
  unfold loaded
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  exact (BitVec.ofInt_natCast 64 (E.bias + f.addr + p)).trans (by
    rw [Function.comp, Nat.add_assoc])

/-- One Asm step from a matched state. -/
theorem Match.advance {E : Env} {ge : genv} (good : E.Good ge) (len : ∀ f ∈ E.table, f.lines.length < 2^64)
    {st st' s} (h : Match E st s) (ht : tick exec ge st = some st') (deep : E.Deep st) (deep' : E.Deep st')
    {raw : Bool} (guard : Guard E.table E.vars ge st raw) (unmarked : Unmarked E.table st)
    (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s (loaded E.bias (addresses E.table st)) t ∧ Arrives E st' t := by
  cases st with
  | State rs m =>
  obtain ⟨f,k,l,A,e,cs,hl,hA,h,hw⟩ := h
  have hlen := len f h.table
  have hk : k < 2^64 := Nat.lt_trans (List.getElem?_eq_some_iff.mp hl).1 hlen
  obtain ⟨fn,rs',m',hc,hx,rfl⟩ := h.instr good hl hlen ht
  have hadd : loaded E.bias (addresses E.table (.State rs m)) = l.emits.map fun p : Nat => E.at f p := by
    rw [E.at_loaded, addresses, h.site good hk]
    dsimp only
    rw [hl]
    rfl
  rw [hadd]
  obtain ⟨formed,cert,_⟩ := (good.sound f h.table).line k l A hl hA
  have mark := unmarked f k l A (h.site good hk) hl hA
  have cert := cert mark
  have fair : l.guard = true → Fair E.table E.vars ge rs m A l.instr := fun hg => by
    have := (guard f k l A (h.site good hk) hl hA).2 hg
    unfold Line.Fair at this
    rwa [mark, if_neg (by decide)] at this
  generalize l.guard = guarded at cert fair
  have lift : (∃ t, Steps E.Stop choices s (l.emits.map fun p : Nat => E.at f p) t ∧
      Match E (.State rs' m') t) → ∃ t, Steps E.Stop choices s (l.emits.map fun p : Nat => E.at f p) t ∧
      Arrives E (.State rs' m') t := fun ⟨t,ht,hm⟩ => ⟨t,ht,.inl hm⟩
  generalize l.instr = i at hx cert fair
  generalize l.emits = emits at cert lift ⊢
  cases cert with
  | plain low code sp blind integers next =>
    exact lift (h.plain_step good formed hw low code sp blind integers next hx choices)
  | enter code _ bare next => exact lift (h.enter_step good formed code bare hw next hx choices)
  | leave code _ whole next => exact lift (h.leave_step good formed code whole next hx choices)
  | own form code inside sp next => exact lift (h.own_step good formed form code inside sp hw next hx choices)
  | argument form code linked inside sp next =>
    exact lift (h.argument_step good formed form code linked inside sp hw next hx choices)
  | store form code clear next => exact lift (h.store_step good len formed deep form code clear hw next hx choices)
  | read form place code clean sp next =>
    exact lift (h.read_step good formed form place code clean sp hw next hx choices)
  | write form place code clean source next =>
    exact lift (h.write_step good len formed form place code clean source hw next hx choices)
  | readVar form code place sp next => exact lift (h.readVar_step good formed form code place sp hw next hx choices)
  | writeVar form code place source next =>
    exact lift (h.writeVar_step good len formed form code place source hw next hx choices)
  | «variable» code place sp next => exact lift (h.variable_step good formed code place sp hw next hx choices)
  | symbol code place sp next => exact lift (h.symbol_step good formed code place sp hw next hx choices)
  | outside code undefined sp next => exact lift (h.outside_step good formed code undefined sp hw next hx choices)
  | absolute code place fixed sp next =>
    exact lift (h.absolute_step good formed code place fixed sp hw next hx choices)
  | callAny checked code clean next =>
    exact lift (h.callAny_step good len formed hw deep' (fair checked) code clean next hx choices)
  | tailAny checked code clean result restored =>
    exact lift (h.tailAny_step good formed (fair checked) code clean result restored hw hx choices)
  | narrow checked sp next => exact lift (h.narrow_step good formed (fair checked) sp hw next hx choices)
  | readAny checked form place code sp next =>
    exact lift (h.readAny_step good len formed (checked.imp_left fair) form place code sp hw next hx choices)
  | writeAny checked form place code next =>
    exact lift (h.writeAny_step good len formed deep (checked.imp_left fair) form place code hw next hx choices)
  | string checked form code count next =>
    exact lift (h.string_step good len formed deep (fair checked) form code count next hx choices)
  | loadV form code place next => exact lift (h.loadV_step good formed form code place hw next hx choices)
  | storeV form code place source next =>
    exact lift (h.storeV_step good len formed form code place source hw next hx choices)
  | spillV form code clear next => exact lift (h.spillV_step good len formed deep form code clear hw next hx choices)
  | anyV checked form place code next =>
    exact lift (h.anyV_step good len formed deep (checked.imp_left fair) form place code hw next hx choices)
  | constant form code place next => exact lift (h.constant_step good formed form code place hw next hx choices)
  | compare checked kind low code sp blind next =>
    exact lift (h.compare_step good formed deep (checked.imp_left fair) kind low code sp blind hw next hx choices)
  | table lea load add jump temps small entry place whole goals =>
    exact lift (h.table_step good formed hc lea load add jump temps small entry place whole goals hx choices)
  | jump code label next => exact lift (h.jump_step good formed hc code label hw next hx choices)
  | branch code known label next other =>
    exact lift (h.branch_step good formed hc code known label hw next other hx choices)
  | call code member goal next => exact lift (h.call_step good len formed hw deep' code member goal next hx choices)
  | tail code member goal result restored =>
    exact lift (h.tail_step good formed code member goal result restored hw hx choices)
  | callOut code member goal next => exact h.callOut_step good len formed deep' code member goal next hx choices
  | tailOut code member goal result restored =>
    exact h.tailOut_step good formed code member goal result restored hx choices
  | ret code restored result => exact h.ret_step good formed code restored result hx choices

theorem Paired.pair {T V f k A pc guard emits i i'} (h : Paired T V f k A pc guard emits i i') :
    ∃ x, Raw.pair i i' = some x := by
  cases h with
  | mk form => exact ⟨_,form⟩

private theorem unsigned_index {k : Nat} (h : k < 2^64) : POfs.unsigned (BitVec.ofNat 64 k) = k := by
  change ((BitVec.ofNat 64 k).toNat : Int) = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The copy which starts at the program counter is that of the line. -/
theorem Match.copyAt {E : Env} {ge : genv} (good : E.Good ge) (len : ∀ f ∈ E.table, f.lines.length < 2^64)
    {rs m s} {f : Fn} {k l A e cs} {H : Raw.Marks} (marks : Marked E.table H)
    (h : Facts E rs m s f k l.pc A e cs) (hl : f.lines[k]? = some l) (hA : l.abs = some A) :
    (l.mark = false → Raw.copyAt H ge rs = none) ∧ (l.mark = true → ∃ l', f.lines[k+1]? = some l' ∧
      Paired E.table E.vars f k A l.pc l.guard l.emits l.instr l'.instr ∧
      Raw.copyAt H ge rs = Raw.pair l.instr l'.instr) := by
  have hlen := len f h.table
  have hk := (List.getElem?_eq_some_iff.mp hl).1
  have hu := unsigned_index (k := k) (by omega)
  have hm := marks f h.table k l hl
  constructor
  · intro hf
    refine Raw.copyAt_none fun b o e => ?_
    rw [h.pc] at e
    cases e
    rw [hu, ← hm, hf]
  · intro ht
    obtain ⟨l',hl',cert⟩ := ((good.sound f h.table).line k l A hl hA).2.2 ht
    refine ⟨l',hl',cert,?_⟩
    obtain ⟨fn,_,hf,hc⟩ := good.found f h.table
    unfold Raw.copyAt
    rw [h.pc]
    dsimp only
    rw [hu, ← hm, ht, if_pos rfl, hf]
    dsimp only
    rw [show ((k : Int) + 1) = ((k+1 : Nat) : Int) from rfl, find_instr_get, find_instr_get, hc, Fn.code,
      List.getElem?_map, List.getElem?_map, hl, hl']
    rfl

/-- One copy from a matched state. -/
theorem Match.copied {E : Env} {ge : genv} (good : E.Good ge) (len : ∀ f ∈ E.table, f.lines.length < 2^64)
    {rs m st' s} (h : Match E (.State rs m) s) {H : Raw.Marks} (marks : Marked E.table H) {r a b w}
    (hc : Raw.copyAt H ge rs = some (r,a,b,w)) (hx : Raw.copy ge r a b w rs m = some st')
    (deep : E.Deep (.State rs m)) (guard : Guard E.table E.vars ge (.State rs m) true) (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s (loaded E.bias (addresses E.table (.State rs m))) t ∧ Arrives E st' t := by
  obtain ⟨f,k,l,A,e,cs,hl,hA,h,hw⟩ := h
  obtain ⟨no,yes⟩ := Match.copyAt good len marks h hl hA
  have mark : l.mark = true := by
    cases hm : l.mark with
    | true => rfl
    | false => rw [no hm] at hc; exact nomatch hc
  obtain ⟨l',hl',cert,he⟩ := yes mark
  rw [hc] at he
  have hlen := len f h.table
  have hk := (List.getElem?_eq_some_iff.mp hl).1
  have hs := h.site good (by omega)
  have hadd : loaded E.bias (addresses E.table (.State rs m)) = l.emits.map fun p : Nat => E.at f p := by
    rw [E.at_loaded, addresses, hs]
    dsimp only
    rw [hl]
    rfl
  rw [hadd]
  have formed := ((good.sound f h.table).line k l A hl hA).1
  have fair := (guard f k l A hs hl hA).2
  generalize l.guard = guarded at cert fair
  generalize l.emits = emits at cert ⊢
  cases cert with
  | mk form load source store target sp free evidence next =>
    have form' := he.trans form
    cases form'
    have fair : FairPair E.table E.vars ge rs m A l.instr l'.instr := by
      rcases evidence with hg | ⟨h1,h2⟩
      · have := fair hg
        unfold Line.Fair at this
        rw [mark, if_pos rfl] at this
        exact this l' hl'
      · intro r' a' b' n' hp
        cases form.symm.trans hp
        exact ⟨.inl h1,.inl h2⟩
    obtain ⟨t,ht,hm⟩ := h.pair_step good len formed deep fair form load source store target sp free hw next hx choices
    exact ⟨t,ht,.inl hm⟩

theorem Done.stuck {E : Env} {ge : genv} {rs m s st'} (h : Done E rs m s)
    (ht : tick exec ge (.State rs m) = some st') : False := by
  obtain ⟨b,o,_,_,_,_,hp,_⟩ := tick_internal ht
  rw [h.pc] at hp
  exact nomatch hp

theorem Waits.stuck {E : Env} {ge : genv} (good : E.Good ge) {rs m s x st'} (h : Waits E rs m s x)
    (ht : tick exec ge (.State rs m) = some st') : False := by
  obtain ⟨b,o,_,_,_,_,hp,hf,_⟩ := tick_internal ht
  obtain ⟨f,hm,hx⟩ := h.member
  rw [h.pc] at hp
  cases hp
  rw [(good.imports f hm x hx).2] at hf
  cases hf

theorem Arrives.matched {E : Env} {ge : genv} (good : E.Good ge) {st st' s} (h : Arrives E st s)
    (ht : tick exec ge st = some st') : Match E st s := by
  rcases h with h | ⟨rs,m,rfl,h⟩ | ⟨rs,m,x,rfl,h⟩
  · exact h
  · exact (h.stuck ht).elim
  · exact (h.stuck good ht).elim

/-- In the code of an internal function the states match. -/
theorem Arrives.internal {E : Env} {ge : genv} (good : E.Good ge) {rs m s b o fn} (h : Arrives E (.State rs m) s)
    (hp : rs .PC = .Vptr b o) (hf : Genv.find_funct_ptr ge b = some (.Internal fn)) : Match E (.State rs m) s := by
  rcases h with h | ⟨rs',m',he,h⟩ | ⟨rs',m',x,he,h⟩
  · exact h
  · cases he
    rw [h.pc] at hp
    exact nomatch hp
  · cases he
    obtain ⟨f,hm,hx⟩ := h.member
    rw [h.pc] at hp
    cases hp
    rw [(good.imports f hm x hx).2] at hf
    cases hf

/-- An Asm execution with all its states, except the last one. -/
inductive Path (ge : genv) : Asm.State → List Asm.State → Asm.State → Prop
  | nil {st} : Path ge st [] st
  | cons {st st' sts u} (one : tick exec ge st = some st') (rest : Path ge st' sts u) :
      Path ge st (st :: sts) u

theorem Path.of_star {ge : genv} {st u : Asm.State} {t : Trace} (h : Smallstep.Star Step ge st t u) :
    ∃ sts, Path ge st sts u := by
  induction h with
  | refl => exact ⟨[],.nil⟩
  | step hs _ _ ih =>
    obtain ⟨sts,h⟩ := ih
    exact ⟨_,.cons hs.2 h⟩

theorem Path.star {ge : genv} {st u sts} (h : Path ge st sts u) : Smallstep.Star Step ge st E0 u := by
  induction h with
  | nil => exact .refl _
  | cons one _ ih => exact .step ⟨rfl,one⟩ ih rfl

theorem Path.unique {ge : genv} {st u sts u' sts'} (h : Path ge st sts u) (h' : Path ge st sts' u')
    (stop : tick exec ge u = none) (stop' : tick exec ge u' = none) : sts = sts' ∧ u = u' := by
  induction h generalizing sts' with
  | nil =>
    cases h' with
    | nil => exact ⟨rfl,rfl⟩
    | cons one => rw [stop] at one; exact nomatch one
  | cons one _ ih =>
    cases h' with
    | nil => rw [stop'] at one; exact nomatch one
    | cons one' rest' =>
      cases Option.some.inj (one.symm.trans one')
      obtain ⟨rfl,rfl⟩ := ih rest' stop
      exact ⟨rfl,rfl⟩

theorem Path.split {ge : genv} {xs ys st y u} (h : Path ge st (xs ++ y :: ys) u) :
    Path ge st xs y ∧ Path ge y (y :: ys) u := by
  induction xs generalizing st with
  | nil =>
    cases h with
    | cons one rest => exact ⟨.nil,.cons one rest⟩
  | cons x xs ih =>
    cases h with
    | cons one rest =>
      obtain ⟨h1,h2⟩ := ih rest
      exact ⟨.cons one h1,h2⟩

/-- The machine follows a whole Asm execution. -/
theorem Path.follow {E : Env} {ge : genv} (good : E.Good ge) (len : ∀ f ∈ E.table, f.lines.length < 2^64)
    {st sts u} (h : Path ge st sts u) : ∀ {s}, Arrives E st s → (∀ x ∈ sts, E.Deep x) → E.Deep u →
      (∀ x ∈ sts, Guard E.table E.vars ge x) →
      ∀ choices, ∃ t, Steps E.Stop choices s (loaded E.bias (trace E.table sts)) t ∧ Arrives E u t := by
  induction h with
  | nil => exact fun h _ _ _ _ => ⟨_,.nil,h⟩
  | @cons st st' sts u one rest ih =>
    intro s h deep last guard choices
    have next : E.Deep st' := by
      cases rest with
      | nil => exact last
      | cons => exact deep _ (.tail _ (.head _))
    obtain ⟨t,ht,hm⟩ := (h.matched good one).advance good len one (deep _ (.head _)) next (guard _ (.head _))
      (guard _ (.head _)).unmarked choices
    obtain ⟨v,hv,hu⟩ := ih hm (fun x hx => deep x (.tail _ hx)) last (fun x hx => guard x (.tail _ hx))
      (fun i => choices (i + (loaded E.bias (addresses E.table st)).length))
    refine ⟨v,?_,hu⟩
    have := ht.append hv
    rwa [← loaded_append] at this

end LCC.Binary.Calls
