/- A certified program with external functions runs its bytes exactly as the
   expanded Asm runs, with the same events. Between two calls this is the
   correspondence of the closed program. A call starts it anew, with the
   memory outside of the program as the external function left it. -/
import LCC.X86.Binary.Calls.Helper

namespace LCC.Binary.Calls.External

open Asm AsmexpandProof
open AsmexpandProof.Open (Meaning places)

/-- Link-time addresses at the entry of an external function: this address,
    or those of the instructions of a function whose code is in the image. -/
def entrance (x : Import) (rs : regset) : List Nat :=
  match x.helper with
  | some k => (k.path rs).map (x.addr + ·)
  | none => [x.addr]

/-- Link-time addresses when an external function is reached. -/
def gates (T : List Fn) : Asm.State → List Nat
  | .State rs _ =>
    match rs .PC with
    | .Vptr b o =>
      if o = POfs.zero then
        match (T.flatMap Fn.imports).find? fun x => decide (x.block = b) with
        | some x => entrance x rs
        | none => []
      else []
    | _ => []

/-- Link-time addresses at one Asm state: of its machine instructions, or of
    the entry of an external function. -/
def visited (T : List Fn) (st : Asm.State) : List Nat := addresses T st ++ gates T st

def trace (T : List Fn) (sts : List Asm.State) : List Nat := sts.flatMap (visited T)

/-! ## Executions of the expanded Asm

The marked copies of bytes are one step each, as in `Raw.semantics`. Without
marks this is `Open.semantics`. -/

inductive Path (F : Meaning) (H : Raw.Marks) (ge : genv) : Asm.State → List Asm.State → Trace → Asm.State → Prop
  | nil {st} : Path F H ge st [] E0 st
  | cons {st st' sts t tr u} (one : Raw.tick F H ge st = some (st',t)) (rest : Path F H ge st' sts tr u) :
      Path F H ge st (st :: sts) (t ** tr) u

theorem Path.of_star {F : Meaning} {H : Raw.Marks} {ge : genv} {st u : Asm.State} {t : Trace}
    (h : Smallstep.Star (Raw.Step F H) ge st t u) : ∃ sts, Path F H ge st sts t u := by
  induction h with
  | refl => exact ⟨[],.nil⟩
  | step hs _ ht ih =>
    obtain ⟨sts,h⟩ := ih
    exact ⟨_,by rw [ht]; exact Path.cons hs h⟩

theorem Path.star {F : Meaning} {H : Raw.Marks} {ge : genv} {st u sts t} (h : Path F H ge st sts t u) :
    Smallstep.Star (Raw.Step F H) ge st t u := by
  induction h with
  | nil => exact .refl _
  | cons one _ ih => exact .step one ih rfl

theorem Path.split {F : Meaning} {H : Raw.Marks} {ge : genv} {xs ys st y tr u} (h : Path F H ge st (xs ++ y :: ys) tr u) :
    ∃ t, Path F H ge st xs t y := by
  induction xs generalizing st tr with
  | nil =>
    cases h with
    | cons one rest => exact ⟨_,.nil⟩
  | cons x xs ih =>
    cases h with
    | cons one rest =>
      obtain ⟨t,h⟩ := ih rest
      exact ⟨_,.cons one h⟩

/-- Reachable from the startup state. -/
def Reached (F : Meaning) (p : Asm.program) (st : Asm.State) (H : Raw.Marks := Raw.nowhere) : Prop :=
  ∃ st₀ t, start p = some st₀ ∧ Smallstep.Star (Raw.Step F H) (Genv.globalenv p) st₀ t st

theorem step_nowhere (F : Meaning) : Raw.Step F Raw.nowhere = Open.Step F := by
  funext ge s t s'
  exact congrArg (· = some (s', t)) (Raw.tick_nowhere s)

theorem reached_nowhere {F : Meaning} {p : Asm.program} {st : Asm.State} : Reached F p st ↔
    ∃ st₀ t, start p = some st₀ ∧ Smallstep.Star (Open.Step F) (Genv.globalenv p) st₀ t st := by
  unfold Reached
  rw [step_nowhere]

/-- Bytes below the return slot that suffice for the program itself. -/
def Enough (F : Meaning) (p : Asm.program) (depth : Nat) (H : Raw.Marks := Raw.nowhere) : Prop :=
  (depth : Int) = outer ∨ (depth : Int) ≤ outer ∧ ∀ st, Reached F p st H → Shallow depth st

/-- The execution meets the condition of every guarded line, and functions
    with code in the image are applied to numbers. -/
def Safe (F : Meaning) (p : Asm.program) (T : List Fn) (V : List Var) (H : Raw.Marks := Raw.nowhere) : Prop :=
  ∀ st, Reached F p st H → Guard T V (Genv.globalenv p) st true ∧ Prepared T st

theorem Safe.closed {F : Meaning} {p : Asm.program} {T V H} (h : Calls.closed T true = true) : Safe F p T V H :=
  fun st _ => ⟨closed_guard h st,closed_prepared h st⟩

theorem Enough.full (F : Meaning) (p : Asm.program) (H : Raw.Marks := Raw.nowhere) : Enough F p 8388600 H :=
  .inl (by decide)

theorem Enough.limit {F : Meaning} {p : Asm.program} {depth : Nat} {H : Raw.Marks} (h : Enough F p depth H) :
    (depth : Int) ≤ outer := by
  rcases h with h | h
  · exact Int.le_of_eq h
  · exact h.1

theorem Path.reached {F : Meaning} {H : Raw.Marks} {p : Asm.program} {st sts tr sf} (hs : start p = some st)
    (path : Path F H (Genv.globalenv p) st sts tr sf) : ∀ x ∈ sts, Reached F p x H := by
  intro x hx
  obtain ⟨xs,ys,rfl⟩ := List.append_of_mem hx
  obtain ⟨t,h⟩ := path.split
  exact ⟨st,t,hs,h.star⟩

theorem Enough.deep {F : Meaning} {H : Raw.Marks} {p : Asm.program} {depth : Nat} (h : Enough F p depth H) {st sts tr sf}
    (hs : start p = some st) (path : Path F H (Genv.globalenv p) st sts tr sf) {E : Env} (hd : E.w.depth = depth) :
    ∀ x ∈ sts, E.Deep x := by
  intro x hx
  subst hd
  rcases h with h | h
  · exact .inl h
  · exact .inr (h.2 x (path.reached hs x hx))

/-! ## Addresses -/

theorem gates_matched {E : Env} {ge : genv} (good : E.Good ge) {st s} (h : Match E st s) : gates E.table st = [] := by
  cases st with
  | State rs m =>
  obtain ⟨f,k,l,A,e,cs,_,_,h⟩ := h
  unfold gates
  dsimp only
  rw [h.pc]
  dsimp only
  split
  · have : ((E.table.flatMap Fn.imports).find? fun x => decide (x.block = f.block)) = none := by
      refine List.find?_eq_none.mpr fun x hx hb => ?_
      obtain ⟨g,hg,hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨fn,_,hf,_⟩ := good.found f h.table
      have := (good.imports g hg x hx).2
      rw [of_decide_eq_true hb, hf] at this
      exact nomatch this
    rw [this]
  · rfl

theorem waits_visited {p : Asm.program} {T V} (h : Linked p T V) {E : Env} (ht : E.table = T)
    (good : E.Good (Genv.globalenv p)) {rs m s x} (hw : Waits E rs m s x) : visited T (.State rs m) = entrance x rs := by
  subst ht
  obtain ⟨f,hf,hx⟩ := hw.member
  have none : addresses E.table (.State rs m) = [] := by
    have : site E.table (.State rs m) = none := by
      unfold site
      dsimp only
      rw [hw.pc]
      dsimp only
      have : (E.table.find? fun g => decide (g.block = x.block)) = none := by
        refine List.find?_eq_none.mpr fun g hg hb => ?_
        obtain ⟨fn,_,hfn,_⟩ := good.found g hg
        have := (good.imports f hf x hx).2
        rw [← of_decide_eq_true hb, hfn] at this
        exact nomatch this
      rw [this]
      rfl
    unfold addresses
    rw [this]
  unfold visited gates
  rw [none]
  dsimp only
  rw [hw.pc]
  dsimp only
  rw [if_pos rfl]
  have hm : x ∈ E.table.flatMap Fn.imports := List.mem_flatMap.mpr ⟨f,hf,hx⟩
  have hb : decide (x.block = x.block) = true := decide_eq_true rfl
  cases hg : (E.table.flatMap Fn.imports).find? fun y => decide (y.block = x.block) with
  | none => exact absurd hb (List.find?_eq_none.mp hg x hm)
  | some y =>
    have hy := of_decide_eq_true (List.find?_some (p := fun y : Import => decide (y.block = x.block)) hg)
    obtain ⟨g,hg',hy'⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hg)
    rw [(h.gates f hf x hx).2.2 g hg' y hy' hy.symm]
    rfl

/-- No instruction of the program is at the entry of an external function. -/
theorem not_gate {p : Asm.program} {T V} {L : Parts} (h : Linked p T V) (lists : L.Lists p T V) {bias : Nat} {st : Asm.State} :
    ∀ w ∈ loaded bias (addresses T st), ¬ L.Gate bias w := by
  rintro w hw ⟨a,name,sg,hg,he⟩
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hw
  obtain ⟨f,hf,x,hx,_,rfl,_⟩ := (lists.gate _ _ _).mp hg
  unfold addresses at hq
  split at hq
  · next g k hs =>
    have hg : g ∈ T := by
      cases st with
      | State rs m =>
      unfold site at hs
      dsimp only at hs
      split at hs <;> try contradiction
      obtain ⟨y,hy,he⟩ := Option.map_eq_some_iff.mp hs
      cases he
      exact List.mem_of_find?_eq_some hy
    cases hl : g.lines[k]? with
    | none => rw [hl] at hq; exact nomatch hq
    | some l =>
      rw [hl] at hq
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hq
      have := h.inside g hg l (List.mem_of_getElem? hl) n hn
      have := (h.gates f hf x hx).1
      have := (h.gates f hf x hx).2.1 g hg
      have : g.addr + g.body.length ≤ 2^45 := h.bounded g hg _ g.main_text
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
  · exact nomatch hq

theorem path_code {k : Helper} {rs : regset} : ∀ n ∈ k.path rs, ∃ i, (n,i) ∈ k.code := by
  intro n hn
  have inside : ∀ {ps : List Nat}, (∀ m ∈ ps, m ∈ k.code.map Prod.fst) → n ∈ ps → ∃ i, (n,i) ∈ k.code := by
    intro ps h hn
    obtain ⟨⟨_,i⟩,hi,rfl⟩ := List.mem_map.mp (h n hn)
    exact ⟨i,hi⟩
  unfold Helper.path at hn
  split at hn
  · split at hn
    · split at hn
      · exact inside (by simp [Helper.code]) hn
      · exact inside (by simp [Helper.code]) hn
    · exact nomatch hn
  · next hk =>
    split at hn
    · cases k with
      | dtou => exact (hk _ _ _ rfl).elim
      | utod | utof =>
        split at hn
        · exact inside (by decide) hn
        · exact inside (by decide) hn
    · exact nomatch hn

/-- Nor is an instruction of a function of the compiler's library. -/
theorem helper_not_gate {p : Asm.program} {T V} {L : Parts} (h : Linked p T V) (lists : L.Lists p T V) {bias : Nat}
    {f x k rs} (hf : f ∈ T) (hx : x ∈ f.imports) (hk : x.helper = some k) :
    ∀ w ∈ loaded bias (entrance x rs), ¬ L.Gate bias w := by
  rintro w hw ⟨a,name,sg,gate,he⟩
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hw
  obtain ⟨g,hg,y,hy,hn,rfl,_⟩ := (lists.gate _ _ _).mp gate
  unfold entrance at hq
  rw [hk] at hq
  obtain ⟨n,hn',rfl⟩ := List.mem_map.mp hq
  obtain ⟨i,hi⟩ := path_code n hn'
  have sound := h.helpers f hf x hx
  rw [hk] at sound
  obtain ⟨_,_,⟨c,hc,ha,code⟩,_⟩ := sound
  have apart := h.helpers g hg y hy
  rw [hn] at apart
  have hin : n < c.2.length := by
    rcases Nat.lt_or_ge n c.2.length with h | h
    · exact h
    · have := code _ hi
      unfold Fn.fetch Fn.leaf at this
      dsimp only at this
      rw [List.drop_eq_nil_of_le h] at this
      exact absurd (this.symm.trans decode_nil) (by simp)
  have := apart f hf c hc
  have := (h.gates g hg y hy).1
  have := h.bounded f hf c (.tail _ hc)
  have := congrArg BitVec.toNat he
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  omega

/-! ## The domain of the external functions -/

/-- The domain is apart from a table with its caller. -/
structure Remote (D : Domain) (E : Env) : Prop where
  stack : ∀ x, D.owns x → x < E.w.top - E.w.depth ∨ E.w.top + 8 ≤ x
  code : ∀ x, D.owns x → ∀ f ∈ E.table, ∀ y ∈ f.texts, x < E.bias + y.1 ∨ E.bias + y.1 + y.2.length ≤ x
  data : ∀ x, D.owns x → E.w.Free x

theorem Remote.of_fits {p : Asm.program} {T V} {L : Parts} (lists : L.Lists p T V) {D : Domain} {bias depth s b full}
    (caller : Caller L bias depth s) (h : D.Fits L bias depth s) : Remote D (env T V b bias depth s full) := by
  refine ⟨h.stack,fun x hx f hf y hy => h.code x _ _ hx ((lists.code _ _).mpr ⟨f,hf,hy⟩),fun x hx b' a n hp => ?_⟩
  have hd := h.data x hx
  rw [← lists.owned caller.still] at hd
  obtain ⟨v,hv,_,rfl,rfl⟩ := placed_inv hp
  have : ¬ (bias + v.addr ≤ x ∧ x < bias + v.addr + v.size) := fun h => hd ⟨v,hv,h⟩
  omega

/-- One call. -/
theorem Waits.advance {p : Asm.program} {T V} {L : Parts} (lists : L.Lists p T V) {F : Meaning} {D : Domain}
    {b bias depth s₀} (still : L.fixed → bias = 0) (aligned : (s₀.regs rsp).toNat % 16 = 8) {mem : Machine.Mem}
    (good : ((env T V b bias depth s₀ true).renew mem).Good (Genv.globalenv p))
    (remote : Remote D (env T V b bias depth s₀ true)) (ready : D.ready mem)
    {rs m s x st tr} (hw : Waits ((env T V b bias depth s₀ true).renew mem) rs m s x) (outside : x.helper = none)
    (one : Open.answer F x.name x.sig rs m = some (st,tr)) {call : State → State × Trace}
    (obeys : Obeys F L D bias depth s₀ call) :
    ¬ (env T V b bias depth s₀ true).Stop s ∧ (call s).2 = tr ∧ D.ready (call s).1.mem ∧
    ((env T V b bias depth s₀ true).renew (call s).1.mem).Good (Genv.globalenv p) ∧
    Arrives ((env T V b bias depth s₀ true).renew (call s).1.mem) st (call s).1 ∧
    ∀ a, a < (s₀.regs rsp).toNat - depth ∨ (s₀.regs rsp).toNat ≤ a → (placed V bias |> fun q =>
      ∀ b' x n, q b' = some (x,n) → a < x ∨ x + n ≤ a) → ¬ D.owns a → (call s).1.mem a = mem a := by
  obtain ⟨f,hf,hx⟩ := hw.member
  obtain ⟨e,cs,h⟩ := hw.entered
  obtain ⟨b',sp,regs,vs,v,ra,hs,hp,hvs,⟨align,vec⟩,hn,ht,hF,top,rfl⟩ := Open.answer_inv one
  rw [h.sp] at hs
  cases hs
  have room : depth < (s₀.regs rsp).toNat := good.fits.room
  have limit : (depth : Int) ≤ outer := good.fits.limit
  have low : e ≤ depth := h.low
  have h0 := outer_eq
  obtain ⟨hreg,hnat⟩ := h.rsp_eq good
  have hnat : (s.regs rsp).toNat = (s₀.regs rsp).toNat - e := hnat
  have fresh : ∀ a, D.owns a → s.mem a = mem a := by
    intro a ha
    refine h.outside a ?_ (remote.data a ha)
    have := remote.stack a ha
    change a < (s₀.regs rsp).toNat - depth ∨ (s₀.regs rsp).toNat ≤ a
    change a < (s₀.regs rsp).toNat - depth ∨ (s₀.regs rsp).toNat + 8 ≤ a at this
    omega
  have granted : Granted D bias depth s₀ s x.addr x.sig := by
    refine ⟨hw.rip,by omega,by omega,?_,fun hv => ?_,D.only _ _ fresh ready⟩
    · rw [ofs_unsigned (by omega) (by omega)] at align
      omega
    · obtain ⟨n,hn⟩ := vec hv
      have hr := h.regs .RAX
      rw [hn] at hr
      have hr : Calls.low (s.regs 0) = I32.repr n := hr
      rw [hr]
      have := n.isLt
      change (BitVec.ofInt 32 ((n : Nat) : Int)).toNat ≤ 8
      rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
      omega
  have seen := h.seen good rfl hvs (places_plain hp) (visible := Visible L bias s₀ s) fun a ha => by
    rcases ha with ha | ⟨b',a',n,hp,h1,h2⟩
    · left
      change (s₀.regs rsp).toNat - e + 8 ≤ a ∧ a < (s₀.regs rsp).toNat at ha
      omega
    · right
      obtain ⟨y,hy,_,rfl,rfl⟩ := placed_inv hp
      rw [← lists.owned still]
      exact ⟨y,hy,h1,h2⟩
  obtain ⟨ans,events⟩ := obeys _ _ _ regs ((lists.gate _ _ _).mpr ⟨f,hf,x,hx,outside,rfl,rfl,rfl⟩) hp s granted _ _ v tr ht seen hF
  have keep : ∀ a, a < (s₀.regs rsp).toNat - depth ∨ (s₀.regs rsp).toNat - e ≤ a → ¬ D.owns a →
      (call s).1.mem a = s.mem a := fun a ha hd => ans.memory a (by omega) hd
  obtain ⟨good',arr⟩ := h.answered good top ans.value hn ans.rip ans.sp ans.kept
    (fun a h1 h2 => keep a (.inr h1) fun ho => by
      have := remote.stack a ho
      change a < (s₀.regs rsp).toNat - depth ∨ (s₀.regs rsp).toNat + 8 ≤ a at this
      change (s₀.regs rsp).toNat - e ≤ a at h1
      change a < (s₀.regs rsp).toNat + 8 at h2
      omega)
    (fun b' a n y hp h1 h2 => by
      have := good.fits.apart _ _ _ hp
      change a + n ≤ (s₀.regs rsp).toNat - depth ∨ (s₀.regs rsp).toNat + 8 ≤ a at this
      refine keep y (by omega) fun ho => ?_
      have := remote.data y ho _ _ _ hp
      omega)
    (fun a h1 ⟨g,hg,y,hy,h2,h3⟩ => by
      change a < (s₀.regs rsp).toNat - depth ∨ (s₀.regs rsp).toNat ≤ a at h1
      refine keep a (by omega) fun ho => ?_
      have := remote.code a ho g hg y hy
      change bias + y.1 ≤ a at h2
      change a < bias + y.1 + y.2.length at h3
      change a < bias + y.1 ∨ bias + y.1 + y.2.length ≤ a at this
      omega)
  refine ⟨not_stop (E := env T V b bias depth s₀ true) good.fits (j := e) (by omega) hreg,events,ans.ready,good',arr,?_⟩
  intro a ha hfree ho
  exact (keep a (by omega) ho).trans (h.outside a ha hfree)

/-! ## The whole execution -/

theorem Path.follow {p : Asm.program} {T V} {L : Parts} (hl : Linked p T V) (lists : L.Lists p T V) {F : Meaning} {D : Domain}
    {b bias depth s₀} (still : L.fixed → bias = 0) (aligned : (s₀.regs rsp).toNat % 16 = 8)
    (remote : Remote D (env T V b bias depth s₀ true)) {st sts tr u}
    {H : Raw.Marks} (marks : Marked T H) (path : Path F H (Genv.globalenv p) st sts tr u) :
    ∀ {mem s}, ((env T V b bias depth s₀ true).renew mem).Good (Genv.globalenv p) → D.ready mem →
      Arrives ((env T V b bias depth s₀ true).renew mem) st s →
      (∀ x ∈ sts, (env T V b bias depth s₀ true).Deep x) → (env T V b bias depth s₀ true).Deep u →
      (∀ x ∈ sts, Guard T V (Genv.globalenv p) x true ∧ Prepared T x) →
      ∀ choices : Nat → Choice, (∀ i, Obeys F L D bias depth s₀ (choices i).call) → ∃ mem' t,
        Moves (L.Gate bias) (env T V b bias depth s₀ true).Stop choices s (loaded bias (trace T sts)) tr t ∧
        Arrives ((env T V b bias depth s₀ true).renew mem') u t ∧
        ∀ a, a < (s₀.regs rsp).toNat - depth ∨ (s₀.regs rsp).toNat ≤ a →
          (env T V b bias depth s₀ true).w.Free a → ¬ D.owns a → mem' a = mem a := by
  induction path with
  | nil => exact fun _ _ h _ _ _ _ _ => ⟨_,_,.nil,h,fun _ _ _ _ => rfl⟩
  | @cons st st' sts t tr u one rest ih =>
    intro mem s good ready h deep last guard choices obeys
    have next : (env T V b bias depth s₀ true).Deep st' := by
      cases rest with
      | nil => exact last
      | cons => exact deep _ (.tail _ (.head _))
    obtain ⟨mem',t',hm,hready,good',harr,hmem⟩ : ∃ mem' t', Moves (L.Gate bias) (env T V b bias depth s₀ true).Stop choices s
        (loaded bias (visited T st)) t t' ∧ D.ready mem' ∧
        ((env T V b bias depth s₀ true).renew mem').Good (Genv.globalenv p) ∧
        Arrives ((env T V b bias depth s₀ true).renew mem') st' t' ∧
        ∀ a, a < (s₀.regs rsp).toNat - depth ∨ (s₀.regs rsp).toNat ≤ a →
          (env T V b bias depth s₀ true).w.Free a → ¬ D.owns a → mem' a = mem a := by
      cases st with
      | State rs m =>
      cases hcopy : Raw.copyAt H (Genv.globalenv p) rs with
      | some c =>
        obtain ⟨r,a,b',w⟩ := c
        obtain ⟨x,hx,he⟩ := Option.map_eq_some_iff.mp (show (Raw.copy _ r a b' w rs m).map (·,E0) = _ by
          rw [← one, Raw.tick, hcopy])
        cases he
        obtain ⟨_,_,_,_,_,hpc,_,hfn,_⟩ := Raw.copyAt_some hcopy
        have hm := h.internal good hpc hfn
        obtain ⟨t',ht,ha⟩ := hm.copied good hl.lengths marks hcopy hx (deep _ (.head _)) (guard _ (.head _)).1
          fun i => (choices i).flags
        have hg := gates_matched good hm
        refine ⟨mem,t',?_,ready,good,ha,fun _ _ _ _ => rfl⟩
        unfold visited
        rw [show gates T (.State rs m) = [] from hg, List.append_nil]
        exact .of_steps ht (not_gate hl lists)
      | none =>
      rw [Raw.tick_open hcopy] at one
      rcases Open.tick_inv one with ⟨closed,rfl⟩ | hcall
      · have hm := h.matched good closed
        have unmarked : Unmarked T (.State rs m) := by
          obtain ⟨f,k,l,A,e,cs,hline,hA,h⟩ := hm
          intro f' k' l' A' hs' hl' hA'
          have hk := (List.getElem?_eq_some_iff.mp hline).1
          have hlen := hl.lengths f h.table
          rw [show site T (.State rs m) = _ from h.site good (by omega)] at hs'
          cases hs'
          cases hline.symm.trans hl'
          cases hk : l.mark with
          | false => rfl
          | true =>
            obtain ⟨_,_,cert,he⟩ := (Match.copyAt good hl.lengths marks h hline hA).2 hk
            obtain ⟨_,form⟩ := cert.pair
            exact nomatch (hcopy.symm.trans he).trans form
        obtain ⟨t',ht,ha⟩ := hm.advance good hl.lengths closed (deep _ (.head _)) next (guard _ (.head _)).1 unmarked
          fun i => (choices i).flags
        have hg := gates_matched good hm
        refine ⟨mem,t',?_,ready,good,ha,fun _ _ _ _ => rfl⟩
        unfold visited
        rw [show gates T (.State rs m) = [] from hg, List.append_nil]
        exact .of_steps ht (not_gate hl lists)
      · obtain ⟨b',ef,hpc,hfn⟩ : ∃ b' ef, rs .PC = .Vptr b' POfs.zero ∧
            Genv.find_funct_ptr (Genv.globalenv p) b' = some (.External ef) := by
          rcases hcall with ⟨_,_,hen,_⟩ | ⟨_,_,hen,_⟩ | ⟨_,_,hen,_⟩
          · obtain ⟨b',ef,hpc,hfn,_⟩ := Open.entered_iff.mp hen
            exact ⟨b',ef,hpc,hfn⟩
          · obtain ⟨b',ef,hpc,hfn,_⟩ := Open.assisted_iff.mp hen
            exact ⟨b',ef,hpc,hfn⟩
          · obtain ⟨b',ef,hpc,hfn,_⟩ := Open.managed_iff.mp hen
            exact ⟨b',ef,hpc,hfn⟩
        rcases h with ⟨f,k,l,A,e,cs,_,_,h⟩ | ⟨rs',m',he,h⟩ | ⟨rs',m',x,he,hw⟩
        · exfalso
          rw [h.pc] at hpc
          injection hpc with hb
          subst hb
          obtain ⟨_,_,hf,_⟩ := good.found f h.table
          rw [hf] at hfn
          exact nomatch hfn
        · exfalso
          cases he
          rw [h.pc] at hpc
          exact nomatch hpc
        · cases he
          have hpc' := hw.pc
          rw [hpc] at hpc'
          cases hpc'
          obtain ⟨f,hf,hx⟩ := hw.member
          have hxf := (good.imports f hf x hx).2
          rw [hfn] at hxf
          cases hxf
          rw [waits_visited hl rfl good hw]
          cases hk : x.helper with
          | some k =>
            -- The code of the function is in the image.
            have sound : ∀ f ∈ T, x ∈ f.imports → k.Sound f x := fun f hf hx => by
              have := hl.helpers f hf x hx
              rw [hk] at this
              exact this
            have lookup : lookup_builtin_function x.name x.sig = some k.builtin := by
              obtain ⟨h1,h2,_⟩ := sound f hf hx
              rw [h1, h2, k.lookup]
            have ef : x.ef = .EF_runtime x.name x.sig := by
              unfold Import.ef
              rw [hk]
              rfl
            rcases hcall with ⟨name,sg,hen,_⟩ | ⟨bf,sg,hen,ans⟩ | ⟨_,_,hen,_⟩
            · exfalso
              obtain ⟨b₁,ef₁,hpc₁,hfn₁,h₁⟩ := Open.entered_iff.mp hen
              cases hpc.symm.trans hpc₁
              cases hfn.symm.trans hfn₁
              rw [ef] at h₁
              simp only [Open.foreign, lookup] at h₁
              cases h₁
            rotate_left
            · exfalso
              obtain ⟨b₁,ef₁,hpc₁,hfn₁,h₁⟩ := Open.managed_iff.mp hen
              cases hpc.symm.trans hpc₁
              cases hfn.symm.trans hfn₁
              rw [ef] at h₁
              cases h₁
            obtain ⟨b₁,ef₁,hpc₁,hfn₁,h₁⟩ := Open.assisted_iff.mp hen
            cases hpc.symm.trans hpc₁
            cases hfn.symm.trans hfn₁
            obtain ⟨t',rfl,ht,hmem,good',harr⟩ := hw.assisted good hk sound
              ((guard _ (.head _)).2 f hf x hx hpc k hk) h₁ ans fun i => (choices i).flags
            obtain ⟨e,cs,hen⟩ := hw.entered
            have same : ∀ a, a < (s₀.regs rsp).toNat - depth ∨ (s₀.regs rsp).toNat ≤ a →
                (env T V b bias depth s₀ true).w.Free a → t'.mem a = mem a := fun a h1 h2 => by
              rw [hmem]
              exact hen.outside a h1 h2
            refine ⟨t'.mem,t',.of_steps ?_ (helper_not_gate hl lists hf hx hk),?_,good',harr,fun a h1 h2 _ => same a h1 h2⟩
            · unfold entrance loaded
              rw [hk]
              dsimp only
              rw [List.map_map]
              exact ht
            · refine D.only _ _ (fun a ha => same a ?_ (remote.data a ha)) ready
              have := remote.stack a ha
              change a < (s₀.regs rsp).toNat - depth ∨ (s₀.regs rsp).toNat + 8 ≤ a at this
              omega
          | none =>
          have ef : x.ef = .EF_external x.name x.sig := by
            unfold Import.ef
            rw [hk]
            rfl
          rcases hcall with ⟨name,sg,hen,ans⟩ | ⟨_,_,hen,_⟩ | ⟨_,_,hen,_⟩
          case inr.inr =>
            obtain ⟨b₁,ef₁,hpc₁,hfn₁,h₁⟩ := Open.managed_iff.mp hen
            cases hpc.symm.trans hpc₁
            cases hfn.symm.trans hfn₁
            rw [ef] at h₁
            cases h₁
          case inr.inl =>
            obtain ⟨b₁,ef₁,hpc₁,hfn₁,h₁⟩ := Open.assisted_iff.mp hen
            cases hpc.symm.trans hpc₁
            cases hfn.symm.trans hfn₁
            rw [ef] at h₁
            cases h₁
          obtain ⟨b₁,ef₁,hpc₁,hfn₁,h₁⟩ := Open.entered_iff.mp hen
          cases hpc.symm.trans hpc₁
          cases hfn.symm.trans hfn₁
          rw [ef] at h₁
          cases h₁
          obtain ⟨go,rfl,hready,good',harr,hmem⟩ := Waits.advance lists still aligned good remote ready hw hk ans (obeys 0)
          refine ⟨_,_,?_,hready,good',harr,hmem⟩
          have hent : entrance x rs = [x.addr] := by
            unfold entrance
            rw [hk]
          rw [hent]
          have hg : L.Gate bias s.rip := ⟨x.addr,_,_,(lists.gate _ _ _).mpr ⟨f,hf,x,hx,hk,rfl,rfl,rfl⟩,hw.rip⟩
          have := Moves.call (stop := (env T V b bias depth s₀ true).Stop) go hg
            (Moves.nil (choices := fun i => choices (i+1)))
          rw [E0_right, hw.rip] at this
          exact this
    obtain ⟨mem'',v,hv,hu,hmem'⟩ := ih good' hready harr (fun x hx => deep x (.tail _ hx)) last
      (fun x hx => guard x (.tail _ hx)) (fun i => choices (i + (loaded bias (visited T st)).length)) fun i => obeys _
    refine ⟨mem'',v,?_,hu,fun a h1 h2 h3 => (hmem' a h1 h2 h3).trans (hmem a h1 h2 h3)⟩
    have := hm.append hv
    rwa [← loaded_append] at this

/-- A complete Asm path fixes the outcome of every caller and all external
    functions which have the meaning. -/
theorem Path.answers {p : Asm.program} {T V} {L : Parts} (lists : L.Lists p T V) (hl : Linked p T V) (whole : Whole p V)
    {F : Meaning} {depth : Nat} {st sts tr sf n} (hs : start p = some st)
    {H : Raw.Marks} (marks : Marked T H) (path : Path F H (Genv.globalenv p) st sts tr sf) {stk : LCC.Block} (exit : exitAt stk sf = some n) (hd : Enough F p depth H)
    (safe : Safe F p T V H) : Answers F L depth (trace T sts) tr n := by
  intro bias s caller D fits choices obeys
  have entry := (lists.caller.mp caller).2
  obtain ⟨b,good,hm⟩ := hl.begins entry hd.limit hs (full := true) fun _ => whole
  have remote : Remote D (env T V b bias depth s true) := .of_fits lists caller fits
  obtain ⟨mem',t,ht,ha,hmem⟩ := path.follow hl lists caller.still fits.aligned remote marks (mem := s.mem) good fits.ready
    (.inl hm) (hd.deep hs path rfl) (exit_deep exit) (fun x hx => safe x (path.reached hs x hx)) choices obeys
  have hr : Returned (Variable V bias) n depth { s with mem := mem' } t :=
    Arrives.returned (T := T) (V := V) (b := b) (s := { s with mem := mem' }) (full := true) ha exit
  rw [env_stop] at ht
  have own := lists.owned (bias := bias) caller.still
  have free : ∀ a, ¬ L.Owned bias a → (env T V b bias depth s true).w.Free a := by
    intro a ha b' x n hp
    rw [← own] at ha
    obtain ⟨v,hv,_,rfl,rfl⟩ := placed_inv hp
    have : ¬ (bias + v.addr ≤ a ∧ a < bias + v.addr + v.size) := fun h => ha ⟨v,hv,h⟩
    omega
  refine ⟨t,ht.finish hr.sp,hr.value,?_,hr.sp,hr.kept,fun a h1 h2 => ?_⟩
  · refine hr.rip.trans (congrArg _ (read_congr fun i hi => ?_))
    change mem' ((s.regs rsp).toNat + i) = s.mem ((s.regs rsp).toNat + i)
    refine hmem _ (.inr (Nat.le_add_right _ _)) (fun b' x n hp => ?_) fun ho => ?_
    · have := good.fits.apart _ _ _ hp
      change x + n ≤ (s.regs rsp).toNat - depth ∨ (s.regs rsp).toNat + 8 ≤ x at this
      omega
    · have := fits.stack _ ho
      omega
  · rw [not_or] at h2
    rw [← own] at h2
    refine (hr.memory a h1 h2.1).trans (hmem a h1 (free a ?_) h2.2)
    rw [← own]
    exact h2.1

theorem terminates_path {F : Meaning} {H : Raw.Marks} {p : Asm.program} {tr : Trace} {n : Int32}
    (h : ProgramBehaves (Raw.semantics F H p) (.Terminates tr n)) :
    ∃ st sts sf, start p = some st ∧ Path F H (Genv.globalenv p) st sts tr sf ∧
      exitAt (Genv.globalenv p).genv_next sf = some n := by
  cases h with
  | program_runs st _ hi hb =>
    cases hb with
    | state_terminates _ sf _ hs hf =>
      obtain ⟨sts,hp⟩ := Path.of_star hs
      exact ⟨st,sts,sf,hi,hp,hf⟩

/-- The behavior of the expanded program may be established in any way, for
    instance by the compiler's correctness. -/
theorem terminates {p : Asm.program} {T V} {L : Parts} (lists : L.Lists p T V) (hl : Linked p T V) (whole : Whole p V)
    {F : Meaning} {H : Raw.Marks} (marks : Marked T H) {tr : Trace} {n : Int32} {depth : Nat}
    (hb : ProgramBehaves (Raw.semantics F H p) (.Terminates tr n)) (hd : Enough F p depth H)
    (safe : Safe F p T V H) : ∃ pcs, Answers F L depth pcs tr n := by
  obtain ⟨st,sts,sf,hs,hp,hx⟩ := terminates_path hb
  exact ⟨_,hp.answers lists hl whole hs marks hx hd safe⟩

/-! ## An evaluator for depth and guarded lines -/

/-- The largest distance of RSP during a complete execution whose states all
    pass a test. -/
def measure (ok : Asm.State → Bool) (F : Meaning) (H : Raw.Marks) (ge : genv) : Nat → Asm.State → Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, st, d =>
    if ok st then
      match Raw.tick F H ge st with
      | none => some (max d (used st))
      | some (st',_) => measure ok F H ge fuel (tidy st') (max d (used st))
    else none

theorem measure_congr {ok : Asm.State → Bool} {F : Meaning} {H K : Raw.Marks} {ge : genv}
    (h : ∀ rs, Raw.copyAt H ge rs = Raw.copyAt K ge rs) : ∀ {fuel st d}, measure ok F H ge fuel st d = measure ok F K ge fuel st d := by
  have : Raw.tick F H ge = Raw.tick F K ge := by
    funext st
    cases st with
    | State rs m => unfold Raw.tick; dsimp only; rw [h]
  intro fuel
  induction fuel with
  | zero => exact fun {_ _} => rfl
  | succ fuel ih =>
    intro st d
    unfold measure
    rw [this]
    split
    · split
      · rfl
      · exact ih
    · rfl

def survey (ok : Asm.State → Bool) (F : Meaning) (p : Asm.program) (fuel : Nat) (H : Raw.Marks := Raw.nowhere) :
    Option Nat := do
  let st ← start p
  let d ← measure ok F H (Genv.globalenv p) fuel st 0
  if (d : Int) ≤ outer then some d else none

private theorem measure_sound {ok : Asm.State → Bool} {F : Meaning} {H : Raw.Marks} {ge : genv} {fuel st c d}
    (h : measure ok F H ge fuel st c = some d) :
    c ≤ d ∧ ∀ {t : Trace} {u}, Smallstep.Star (Raw.Step F H) ge st t u → used u ≤ d ∧ ok u = true := by
  induction fuel generalizing st c with
  | zero => exact nomatch h
  | succ fuel ih =>
    rw [measure] at h
    split at h <;> try contradiction
    next hok =>
    split at h
    · next hn =>
      cases h
      refine ⟨Nat.le_max_left _ _,fun hs => ?_⟩
      cases hs with
      | refl => exact ⟨Nat.le_max_right _ _,hok⟩
      | step one => rw [Raw.Step, hn] at one; exact nomatch one
    · next st' _ hn =>
      obtain ⟨hd,hr⟩ := ih h
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) hd,fun hs => ?_⟩
      cases hs with
      | refl => exact ⟨Nat.le_trans (Nat.le_max_right _ _) hd,hok⟩
      | step one rest =>
        rw [Raw.Step, hn] at one
        cases one
        rw [tidy_eq] at hr
        exact hr rest

theorem survey_sound {ok : Asm.State → Bool} {F : Meaning} {H : Raw.Marks} {p : Asm.program} {fuel d}
    (h : survey ok F p fuel H = some d) : Enough F p d H ∧ ∀ st, Reached F p st H → ok st = true := by
  simp only [survey, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨st,hs,d',hd,h⟩ := h
  split at h <;> try contradiction
  next hle =>
  cases h
  have key : ∀ u, Reached F p u H → used u ≤ d ∧ ok u = true := by
    rintro u ⟨st₀,t,hs',hstar⟩
    cases Option.some.inj (hs.symm.trans hs')
    exact (measure_sound hd).2 hstar
  exact ⟨.inr ⟨hle,fun u hu => used_shallow (key u hu).1⟩,fun u hu => (key u hu).2⟩

/-- The conditions of `Safe` at one state. -/
def passes (T : List Fn) (V : List Var) (ge : genv) (st : Asm.State) : Bool := guarded T V ge st true && prepared T st

theorem survey_safe {F : Meaning} {H : Raw.Marks} {p : Asm.program} {T V fuel d}
    (h : survey (passes T V (Genv.globalenv p)) F p fuel H = some d) : Enough F p d H ∧ Safe F p T V H :=
  ⟨(survey_sound h).1,fun st hs => by
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp ((survey_sound h).2 st hs)
    exact ⟨guarded_sound h1,prepared_sound h2⟩⟩

end LCC.Binary.Calls.External
