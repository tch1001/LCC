/- A certified program with external functions runs its bytes exactly as the
   expanded Asm runs, with the same events. Between two calls this is the
   correspondence of the closed program. A call starts it anew, with the
   memory outside of the program as the external function left it. -/
import LCC.X86.Binary.Calls.Change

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

inductive Path (F : Service) (H : Raw.Marks) (ge : genv) : Asm.State → List Asm.State → Trace → Asm.State → Prop
  | nil {st} : Path F H ge st [] E0 st
  | cons {st st' sts t tr u} (one : F.tick H ge st = some (st',t)) (rest : Path F H ge st' sts tr u) :
      Path F H ge st (st :: sts) (t ** tr) u

theorem Path.of_star {F : Service} {H : Raw.Marks} {ge : genv} {st u : Asm.State} {t : Trace}
    (h : Smallstep.Star (F.Step H) ge st t u) : ∃ sts, Path F H ge st sts t u := by
  induction h with
  | refl => exact ⟨[],.nil⟩
  | step hs _ ht ih =>
    obtain ⟨sts,h⟩ := ih
    exact ⟨_,by rw [ht]; exact Path.cons hs h⟩

theorem Path.star {F : Service} {H : Raw.Marks} {ge : genv} {st u sts t} (h : Path F H ge st sts t u) :
    Smallstep.Star (F.Step H) ge st t u := by
  induction h with
  | nil => exact .refl _
  | cons one _ ih => exact .step one ih rfl

theorem Path.split {F : Service} {H : Raw.Marks} {ge : genv} {xs ys st y tr u} (h : Path F H ge st (xs ++ y :: ys) tr u) :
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
def Reached (F : Service) (p : Asm.program) (st : Asm.State) (H : Raw.Marks := Raw.nowhere) : Prop :=
  ∃ st₀ t, start p = some st₀ ∧ Smallstep.Star (F.Step H) (Genv.globalenv p) st₀ t st

theorem step_nowhere (F : Meaning) : Raw.Step F Raw.nowhere = Open.Step F := by
  funext ge s t s'
  exact congrArg (· = some (s', t)) (Raw.tick_nowhere s)

theorem reached_nowhere {F : Meaning} {p : Asm.program} {st : Asm.State} : Reached F p st ↔
    ∃ st₀ t, start p = some st₀ ∧ Smallstep.Star (Open.Step F) (Genv.globalenv p) st₀ t st := by
  rw [← step_nowhere]
  exact Iff.rfl

/-- Bytes below the return slot that suffice for the program itself. -/
def Enough (F : Service) (p : Asm.program) (depth : Nat) (H : Raw.Marks := Raw.nowhere) : Prop :=
  (depth : Int) = outer ∨ (depth : Int) ≤ outer ∧ ∀ st, Reached F p st H → Shallow depth st

/-- The execution meets the condition of every guarded line, functions with
    code in the image are applied to numbers, and external functions write
    where the program has data. -/
def Safe (F : Service) (p : Asm.program) (T : List Fn) (V : List Var) (H : Raw.Marks := Raw.nowhere) : Prop :=
  ∀ st, Reached F p st H → Guard T V (Genv.globalenv p) st true ∧ Prepared T st ∧ F.Sound T V (Genv.globalenv p) st

theorem Safe.closed {F : Meaning} {p : Asm.program} {T V H} (h : Calls.closed T true = true) : Safe F p T V H :=
  fun st _ => ⟨closed_guard h st,closed_prepared h st,by
    cases st
    exact fun _ e => nomatch e⟩

theorem Enough.full (F : Service) (p : Asm.program) (H : Raw.Marks := Raw.nowhere) : Enough F p 8388600 H :=
  .inl (by decide)

theorem Enough.limit {F : Service} {p : Asm.program} {depth : Nat} {H : Raw.Marks} (h : Enough F p depth H) :
    (depth : Int) ≤ outer := by
  rcases h with h | h
  · exact Int.le_of_eq h
  · exact h.1

theorem Path.reached {F : Service} {H : Raw.Marks} {p : Asm.program} {st sts tr sf} (hs : start p = some st)
    (path : Path F H (Genv.globalenv p) st sts tr sf) : ∀ x ∈ sts, Reached F p x H := by
  intro x hx
  obtain ⟨xs,ys,rfl⟩ := List.append_of_mem hx
  obtain ⟨t,h⟩ := path.split
  exact ⟨st,t,hs,h.star⟩

theorem Enough.deep {F : Service} {H : Raw.Marks} {p : Asm.program} {depth : Nat} (h : Enough F p depth H) {st sts tr sf}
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
  obtain ⟨f,k,l,A,e,cs,_,_,h,_⟩ := h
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

/-- A region of the domain is a place for a block. -/
theorem Remote.room {D : Domain} {E : Env} (h : Remote D E) {heap : Places} (room : E.Room heap) {b a n}
    (new : Pos.lt E.w.stk b) (range : 0 < a ∧ a + n < 2^64) (own : D.owns a ∧ ∀ x, a ≤ x → x < a + n → D.owns x) :
    E.Room (put heap b (a,n)) := by
  refine room.put new range ?_ fun f hf x hx i hi => ?_
  · rcases h.stack a own.1 with h1 | h1
    · left
      by_cases h2 : a + n ≤ E.w.top - E.w.depth
      · exact h2
      · have := h.stack _ (own.2 (E.w.top - E.w.depth) (by omega) (by omega))
        omega
    · exact .inr h1
  · by_cases h1 : a ≤ E.bias + x.1 + i ∧ E.bias + x.1 + i < a + n
    · have := h.code _ (own.2 _ h1.1 h1.2) f hf x hx
      omega
    · omega

/-! ## Both executions at one moment -/

def memory : Asm.State → LCC.Mem
  | .State _ m => m

/-- `heap` has the blocks from `malloc` which there have been so far and H are
    those in use. Later blocks may be anywhere: the correspondence does not
    speak about them, whatever their places will be. `mem` is the memory as the
    last external function has left it. -/
structure Runs (p : Asm.program) (T : List Fn) (V : List Var) (D : Domain) (b : LCC.Block) (bias depth : Nat) (s₀ : State)
    (heap : Places) (H : List (Nat × Nat)) (mem : Machine.Mem) (st : Asm.State) (s : State) : Prop where
  good : ∀ h, (env T V b bias depth s₀ true).Room h →
    (((env T V b bias depth s₀ true).with h).renew mem).Good (Genv.globalenv p)
  ready : D.ready H mem
  room : (env T V b bias depth s₀ true).Room heap
  blocks : Heap D.owns heap H b (memory st)
  arrives : ∀ h, Extends heap h → (env T V b bias depth s₀ true).Room h →
    Arrives (((env T V b bias depth s₀ true).with h).renew mem) st s

theorem Extends.refl (h : Places) : Extends h h := fun _ _ h => h

theorem Steps.unique {stop choices s ws t t'} (a : Steps stop choices s ws t) (b : Steps stop choices s ws t') : t = t' := by
  induction a with
  | nil => cases b; rfl
  | cons go one _ ih =>
    cases b with
    | cons _ one' rest =>
      cases Option.some.inj (one.symm.trans one')
      exact ih rest

/-- The machine does the same for all places of later blocks. -/
theorem together {R : Places → Prop} {P : Places → State → Prop} {heap : Places} {stop choices s ws} (room : R heap)
    (all : ∀ h, Extends heap h → R h → ∃ t, Steps stop choices s ws t ∧ P h t) :
    ∃ t, Steps stop choices s ws t ∧ ∀ h, Extends heap h → R h → P h t := by
  obtain ⟨t,ht,_⟩ := all heap (Extends.refl _) room
  refine ⟨t,ht,fun h he hr => ?_⟩
  obtain ⟨t',ht',hp⟩ := all h he hr
  rw [Steps.unique ht ht']
  exact hp

section Calls
variable {p : Asm.program} {T : List Fn} {V : List Var} {L : Parts} {F : Meaning} {D : Domain} {b : LCC.Block}
  {bias depth : Nat} {s₀ : State} {heap : Places} {H : List (Nat × Nat)} {mem : Machine.Mem} {rs : regset} {m : LCC.Mem}
  {s : State}

/-- Memory outside of the stack region, the variables and the blocks in use
    is as it was after the last call. -/
theorem Runs.fresh (r : Runs p T V D b bias depth s₀ heap H mem (.State rs m) s) {e cs n y}
    (h : Entered (((env T V b bias depth s₀ true).with heap).renew mem) rs m s e cs n y) {a : Nat}
    (ha : a < (s₀.regs rsp).toNat - depth ∨ (s₀.regs rsp).toNat ≤ a) (free : (env T V b bias depth s₀ true).w.Free a)
    (hn : ¬ Held H a) : s.mem a = mem a := by
  refine h.outside a ha fun b' a' n' hp => ?_
  rcases or_inv hp with hp | ⟨_,hp⟩
  · exact free _ _ _ hp
  · have : ¬ (a' ≤ a ∧ a < a' + n') := fun h => hn (r.blocks.held hp h.1 h.2)
    omega

/-- Code is where it was, if the last call has kept it. -/
theorem Runs.keeps (r : Runs p T V D b bias depth s₀ heap H mem (.State rs m) s) {e cs n y}
    (h : Entered (((env T V b bias depth s₀ true).with heap).renew mem) rs m s e cs n y)
    (remote : Remote D (env T V b bias depth s₀ true)) {H' : List (Nat × Nat)} {t : State} (low : e ≤ depth)
    (back : Back D depth s₀ H' s t) : ∀ h, (env T V b bias depth s₀ true).Room h →
      (((env T V b bias depth s₀ true).with h).renew t.mem).Good (Genv.globalenv p) := by
  intro h' room
  have good := r.good heap r.room
  refine (r.good h' room).renew (mm := t.mem) fun a h1 ⟨f,hf,x,hx,h2,h3⟩ => ?_
  have own : ¬ D.owns a := fun ho => by
    have := remote.code a ho f hf x hx
    change bias + x.1 ≤ a at h2
    change a < bias + x.1 + x.2.length at h3
    change a < bias + x.1 ∨ bias + x.1 + x.2.length ≤ a at this
    omega
  have hnat : (s.regs rsp).toNat = (s₀.regs rsp).toNat - e := (h.rsp_eq good).2
  change a < (s₀.regs rsp).toNat - depth ∨ (s₀.regs rsp).toNat ≤ a at h1
  refine (back.memory a (by omega) (.inl own)).trans (h.outside a h1 fun b' a' n' hp => ?_)
  have := good.constant f hf x hx (a - (bias + x.1)) (by
    change bias + x.1 ≤ a at h2
    change a < bias + x.1 + x.2.length at h3
    omega) b' a' n' hp
  change bias + x.1 + (a - (bias + x.1)) < a' ∨ a' + n' ≤ bias + x.1 + (a - (bias + x.1)) at this
  change bias + x.1 ≤ a at h2
  omega

theorem Runs.region {e : Nat} (remote : Remote D (env T V b bias depth s₀ true)) {t : State} (low : e ≤ depth)
    (hnat : (s.regs rsp).toNat = (s₀.regs rsp).toNat - e) (back : Back D depth s₀ H s t) :
    ∀ a, (s₀.regs rsp).toNat - e ≤ a → a < (s₀.regs rsp).toNat + 8 → t.mem a = s.mem a := by
  intro a h1 h2
  refine back.memory a (by omega) (.inl fun ho => ?_)
  have := remote.stack a ho
  change a < (s₀.regs rsp).toNat - depth ∨ (s₀.regs rsp).toNat + 8 ≤ a at this
  omega

/-- The bytes of all blocks in use are kept. -/
theorem Runs.data {e : Nat} (remote : Remote D (env T V b bias depth s₀ true)) {t : State} (low : e ≤ depth)
    (hnat : (s.regs rsp).toNat = (s₀.regs rsp).toNat - e) (back : Back D depth s₀ H s t) {m' : LCC.Mem}
    (blocks : Heap D.owns heap H b m') {h : Places} (ext : Extends heap h) (room : (env T V b bias depth s₀ true).Room h)
    (fits : ((env T V b bias depth s₀ true).with h).w.Fits)
    (bounded : ∀ b' a n, ((env T V b bias depth s₀ true).with h).w.place b' = some (a,n) → ∀ o k q, Mem.perm m' b' o k q → o < n) :
    ∀ b' a n (i : Nat), ((env T V b bias depth s₀ true).with h).w.place b' = some (a,n) →
      Mem.perm m' b' i .Cur .Nonempty → t.mem (a+i) = s.mem (a+i) := by
  intro b' a n i hp live
  have hi := bounded _ _ _ hp _ _ _ live
  have := fits.apart _ _ _ hp
  change a + n ≤ (s₀.regs rsp).toNat - depth ∨ (s₀.regs rsp).toNat + 8 ≤ a at this
  refine back.memory _ (by omega) ?_
  rcases or_inv hp with hv | ⟨_,hh⟩
  · refine .inl fun ho => ?_
    have := remote.data _ ho _ _ _ hv
    omega
  · obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (blocks.known _ _ _ _ (room.new _ _ hh) live)
    cases (ext _ _ hx).symm.trans hh
    exact .inr ⟨_,blocks.live _ _ _ _ _ hx live,Nat.le_add_right _ _,by dsimp only; omega⟩

theorem Runs.granted (r : Runs p T V D b bias depth s₀ heap H mem (.State rs m) s) {x e cs n y}
    (remote : Remote D (env T V b bias depth s₀ true)) (rip : s.rip = BitVec.ofNat 64 (bias + x))
    (h : Entered (((env T V b bias depth s₀ true).with heap).renew mem) rs m s e cs n y)
    (aligned : (s₀.regs rsp).toNat % 16 = 8) (align : POfs.unsigned (ofs (e : Int)) % 16 = 8) {sg : Signature}
    (vec : sg.sig_cc.cc_vararg.isSome = true → ∃ n : Fin 9, rs (.IR .RAX) = .Vint (I32.repr n)) :
    Granted D bias depth s₀ H s x sg := by
  have good := r.good heap r.room
  have room : depth < (s₀.regs rsp).toNat := good.fits.room
  have limit : (depth : Int) ≤ outer := good.fits.limit
  have low : e ≤ depth := h.low
  have h0 := outer_eq
  have hnat : (s.regs rsp).toNat = (s₀.regs rsp).toNat - e := (h.rsp_eq good).2
  refine ⟨rip,by omega,by omega,?_,fun hv => ?_,D.only _ _ _ (fun a ha hn => ?_) r.ready⟩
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
  · refine r.fresh h ?_ (remote.data a ha) hn
    have := remote.stack a ha
    change a < (s₀.regs rsp).toNat - depth ∨ (s₀.regs rsp).toNat + 8 ≤ a at this
    omega

theorem Runs.go (r : Runs p T V D b bias depth s₀ heap H mem (.State rs m) s) {e cs n y}
    (h : Entered (((env T V b bias depth s₀ true).with heap).renew mem) rs m s e cs n y) :
    ¬ (env T V b bias depth s₀ true).Stop s := by
  have good := r.good heap r.room
  have limit : (depth : Int) ≤ outer := good.fits.limit
  have low : e ≤ depth := h.low
  have h0 := outer_eq
  exact not_stop (E := ((env T V b bias depth s₀ true).with heap).renew mem) good.fits (j := e) (by omega) (h.rsp_eq good).1

/-- Memory which the program and the external functions do not have is kept. -/
theorem Runs.others (r : Runs p T V D b bias depth s₀ heap H mem (.State rs m) s) {e cs n y}
    (h : Entered (((env T V b bias depth s₀ true).with heap).renew mem) rs m s e cs n y) {H' : List (Nat × Nat)} {t : State}
    (back : Back D depth s₀ H' s t) : ∀ a, a < (s₀.regs rsp).toNat - depth ∨ (s₀.regs rsp).toNat ≤ a →
      (env T V b bias depth s₀ true).w.Free a → ¬ D.owns a → t.mem a = mem a := by
  intro a ha free ho
  have hnat : (s.regs rsp).toNat = (s₀.regs rsp).toNat - e := (h.rsp_eq (r.good heap r.room)).2
  refine (back.memory a (by omega) (.inl ho)).trans (h.outside a ha fun b' a' n' hp => ?_)
  rcases or_inv hp with hp | ⟨_,hp⟩
  · exact free _ _ _ hp
  · have : ¬ (a' ≤ a ∧ a < a' + n') := fun h => ho ((r.blocks.owned _ _ hp).2 a h.1 h.2)
    omega

/-- After a call which has kept the memory of the program. -/
theorem Runs.returns (r : Runs p T V D b bias depth s₀ heap H mem (.State rs m) s)
    (remote : Remote D (env T V b bias depth s₀ true)) {x : Import} (hw : ∀ h, Extends heap h →
      (env T V b bias depth s₀ true).Room h → Waits (((env T V b bias depth s₀ true).with h).renew mem) rs m s x)
    {t : State} (back : Back D depth s₀ H s t) (ready : D.ready H t.mem) {e : Nat}
    (hsp : rs (.IR .RSP) = .Vptr b (ofs (e : Int))) {v ra} {sg : Signature}
    (top : Mem.loadv Mptr m (.Vptr b (ofs (e : Int))) = some ra)
    (value : ∀ h, Extends heap h → (env T V b bias depth s₀ true).Room h →
      Rel ((env T V b bias depth s₀ true).with h).w v (result sg t) ∧
      (x.result.clean = true → Clean ((env T V b bias depth s₀ true).with h).w v (result sg t))) :
    Runs p T V D b bias depth s₀ heap H t.mem (Open.resumed (Open.outcome sg) v ra b (ofs (e : Int)) rs m) t ∧
    ∀ a, a < (s₀.regs rsp).toNat - depth ∨ (s₀.regs rsp).toNat ≤ a →
      (env T V b bias depth s₀ true).w.Free a → ¬ D.owns a → t.mem a = mem a := by
  obtain ⟨e₀,cs,h⟩ := (hw heap (Extends.refl _) r.room).entered
  have good' := r.keeps h remote h.low back
  refine ⟨⟨good',ready,r.room,r.blocks.same rfl,fun h' ext room => ?_⟩,r.others h back⟩
  obtain ⟨e',cs',hen⟩ := (hw h' ext room).entered
  have hs := hen.sp
  rw [hsp] at hs
  have hgood := r.good h' room
  have low' : e' ≤ depth := hen.low
  have hnat' : (s.regs rsp).toNat = (s₀.regs rsp).toNat - e' := (hen.rsp_eq hgood).2
  have same : ofs (e : Int) = ofs (e' : Int) := by injection hs
  rw [same] at top ⊢
  obtain ⟨v1,v2⟩ := value h' ext room
  exact hen.answered hgood x.result_short top v1 v2 back.rip back.sp back.kept
    (Runs.region remote low' hnat' back)
    (Runs.data remote low' hnat' back r.blocks ext room hgood.fits hen.data.bounded) (good' h' room)

/-- What an external function may see. -/
theorem Runs.visible (r : Runs p T V D b bias depth s₀ heap H mem (.State rs m) s) (lists : L.Lists p T V)
    (still : L.fixed → bias = 0) {e : Nat} (hnat : (s.regs rsp).toNat = (s₀.regs rsp).toNat - e) :
    ∀ a, ((s₀.regs rsp).toNat - e + 8 ≤ a ∧ a < (s₀.regs rsp).toNat) ∨
      (∃ b' a' n, ((env T V b bias depth s₀ true).with heap).w.place b' = some (a',n) ∧ a' ≤ a ∧ a < a' + n) →
      Visible L bias s₀ H s a := fun a ha => by
  rcases ha with ha | ⟨b',a',n,hp,h1,h2⟩
  · left
    omega
  · right
    rcases or_inv hp with hp | ⟨_,hp⟩
    · left
      obtain ⟨y,hy,_,rfl,rfl⟩ := placed_inv hp
      rw [← lists.owned still]
      exact ⟨y,hy,h1,h2⟩
    · exact .inr (r.blocks.held hp h1 h2)

/-- A call of a function with a meaning. -/
theorem Runs.called (r : Runs p T V D b bias depth s₀ heap H mem (.State rs m) s) (lists : L.Lists p T V)
    (still : L.fixed → bias = 0) (aligned : (s₀.regs rsp).toNat % 16 = 8) (remote : Remote D (env T V b bias depth s₀ true))
    {x : Import} (hw : ∀ h, Extends heap h → (env T V b bias depth s₀ true).Room h →
      Waits (((env T V b bias depth s₀ true).with h).renew mem) rs m s x)
    (outside : x.helper = none) (plain : managing x.name = false) {st tr}
    (one : Open.answer F x.name x.sig rs m = some (st,tr)) {call : State → State × Trace}
    (obeys : Obeys F L D bias depth s₀ call) :
    (call s).2 = tr ∧ Runs p T V D b bias depth s₀ heap H (call s).1.mem st (call s).1 ∧
    ∀ a, a < (s₀.regs rsp).toNat - depth ∨ (s₀.regs rsp).toNat ≤ a →
      (env T V b bias depth s₀ true).w.Free a → ¬ D.owns a → (call s).1.mem a = mem a := by
  have good := r.good heap r.room
  have hw₀ := hw heap (Extends.refl _) r.room
  obtain ⟨f,hf,hx⟩ := hw₀.member
  obtain ⟨e,cs,h⟩ := hw₀.entered
  obtain ⟨b',sp,regs,vs,v,ra,hs,hp,hvs,⟨align,vec⟩,hn,ht,hF,top,rfl⟩ := Open.answer_inv one
  have hsp := h.sp
  rw [hs] at hsp
  cases hsp
  have low : e ≤ depth := h.low
  have hnat : (s.regs rsp).toNat = (s₀.regs rsp).toNat - e := (h.rsp_eq good).2
  have granted : Granted D bias depth s₀ H s x.addr x.sig := r.granted remote hw₀.rip h aligned align vec
  have seen := h.seen good rfl hvs (places_plain hp) (visible := Visible L bias s₀ H s) (r.visible lists still hnat)
  obtain ⟨ans,events⟩ := obeys.answers _ rfl _ _ _ regs ((lists.gate _ _ _).mpr ⟨f,hf,x,hx,outside,rfl,rfl,rfl⟩) plain hp H s
    granted _ _ v tr ht seen hF
  exact ⟨events,r.returns remote hw ans.back ans.ready hs top fun _ _ _ =>
    ⟨(ans.value.clean hn).rel,fun _ => ans.value.clean hn⟩⟩

/-- A call of a function which writes memory. The registers are those of the
    moment before it. -/
theorem Runs.wrote (r : Runs p T V D b bias depth s₀ heap H mem (.State rs m) s) (hl : Linked p T V)
    (lists : L.Lists p T V)
    (still : L.fixed → bias = 0) (aligned : (s₀.regs rsp).toNat % 16 = 8) (remote : Remote D (env T V b bias depth s₀ true))
    {x : Import} (hw : ∀ h, Extends heap h → (env T V b bias depth s₀ true).Room h →
      Waits (((env T V b bias depth s₀ true).with h).renew mem) rs m s x)
    (outside : x.helper = none) (plain : managing x.name = false) {st tr} {W : LCC.Cparser.CSemantics.Objects.Writer}
    (one : Write.serve (Open.change W) x.name x.sig rs m = some (st,tr))
    (foreign : Open.entered (Genv.globalenv p) rs = some (x.name,x.sig))
    (sound : (Service.writes W).Sound T V (Genv.globalenv p) (.State rs m)) {call : State → State × Trace}
    (obeys : Obeys (.writes W) L D bias depth s₀ call) :
    (call s).2 = tr ∧ Runs p T V D b bias depth s₀ heap H (call s).1.mem st (call s).1 ∧
    ∀ a, a < (s₀.regs rsp).toNat - depth ∨ (s₀.regs rsp).toNat ≤ a →
      (env T V b bias depth s₀ true).w.Free a → ¬ D.owns a → (call s).1.mem a = mem a := by
  have good := r.good heap r.room
  have hw₀ := hw heap (Extends.refl _) r.room
  obtain ⟨f,hf,hx⟩ := hw₀.member
  obtain ⟨e,cs,h⟩ := hw₀.entered
  obtain ⟨b',sp,regs,vs,v,ps,m₀,m',ra,hs,hp,hvs,⟨align,vec⟩,ht,hG,hidden,hpatch,top,rfl⟩ := Write.serve_iff.mp one
  have hsp := h.sp
  rw [hs] at hsp
  cases hsp
  have h0 := outer_eq
  have limit : (depth : Int) ≤ outer := good.fits.limit
  have low : e ≤ depth := h.low
  have hnat : (s.regs rsp).toNat = (s₀.regs rsp).toNat - e := (h.rsp_eq good).2
  have granted : Granted D bias depth s₀ H s x.addr x.sig := r.granted remote hw₀.rip h aligned align vec
  have seen := (h.seen good rfl hvs (places_plain hp) (visible := Visible L bias s₀ H s)
    (r.visible lists still hnat)).less fun _ _ _ => conceal_byte
  obtain ⟨as,eff,X,has,hr,hv,hps,rfl⟩ := Open.change_iff.mp hG
  have stand : ∀ h', Extends heap h' → (env T V b bias depth s₀ true).Room h' →
      Stand ((env T V b bias depth s₀ true).with h').w vs (regs.map (·.word s)) := fun h' ext room => by
    obtain ⟨e',cs',hen⟩ := (hw h' ext room).entered
    have hs' := hen.sp
    rw [hs] at hs'
    have same : ofs (e : Int) = ofs (e' : Int) := by injection hs'
    rw [same] at hvs
    obtain ⟨h1,h2⟩ := hen.arguments (r.good h' room) hvs (places_plain hp)
    exact .of_zip (by rw [h1, List.length_map]) h2
  obtain ⟨ans,events⟩ := obeys.changes _ rfl _ _ _ regs ((lists.gate _ _ _).mpr ⟨f,hf,x,hx,outside,rfl,rfl,rfl⟩) plain hp H s
    granted _ _ as eff X v ht seen has hr hv
    (h.covered good rfl (stand heap (Extends.refl _) r.room) hps (r.visible lists still hnat))
  -- The condition of the run, in the whole memory.
  obtain ⟨Z,hz⟩ := LCC.Cparser.CSemantics.Objects.Reader.run_of_byte (m' := m) (vs' := vs) (fun hb => by
    obtain ⟨b',q,hv,hl,rfl⟩ := LCC.Cparser.CSemantics.Objects.Reader.byte_iff.mp hb
    exact ⟨_,LCC.Cparser.CSemantics.Objects.Reader.byte_iff.mpr ⟨b',q,hv,conceal_loadbytes hl,rfl⟩⟩) _ hr
  have fair := sound W rfl _ _ foreign _ _ _ _ _ _ _ hs hp hvs has hz
  have hw₁ : ∀ h', Extends heap h' → (env T V b bias depth s₀ true).Room h' →
      Waits (((env T V b bias depth s₀ true).with h').renew mem) rs m'
        { s with mem := pour (regs.map (·.word s)) eff.writes s.mem } x := fun h' ext room => by
    have w := hw h' ext room
    obtain ⟨e',cs',hen⟩ := w.entered
    have hs' := hen.sp
    exact ⟨w.pc,w.rip,w.member,e',cs',hen.change
      (hen.scene.pours (r.good h' room) hl.lengths hs' hen.low (stand h' ext room) fair (conceal_patches hps) hpatch)⟩
  have r₁ : Runs p T V D b bias depth s₀ heap H mem (.State rs m')
      { s with mem := pour (regs.map (·.word s)) eff.writes s.mem } :=
    ⟨r.good,r.ready,r.room,r.blocks.same (patch_footprint hpatch),fun h' ext room => .inr (.inr ⟨_,_,_,rfl,hw₁ h' ext room⟩)⟩
  have top' : Mem.loadv Mptr m' (.Vptr b (ofs (e : Int))) = some ra := by
    refine patch_apart (fun y h1 h2 => ?_) hidden hpatch top
    have := mptr_size
    unfold Open.hidden
    refine decide_eq_true ?_
    omega
  refine ⟨events,r₁.returns remote hw₁ ans.back ans.ready hs top' fun h' ext room => ?_⟩
  obtain ⟨v1,v2⟩ := ans.value.rel (stand h' ext room) hv
  refine ⟨v1,fun hc => v2 fun ht => ?_⟩
  unfold Import.result at hc
  unfold managing at plain
  rw [if_pos ⟨ht,fun e => by rw [e] at plain; exact nomatch plain⟩] at hc
  exact nomatch hc

theorem newer (oldT : ∀ f ∈ T, Pos.lt f.block b) (oldV : ∀ v ∈ V, Pos.lt v.block b) {b' : LCC.Block} (h : Pos.lt b b') :
    placed V bias b' = none ∧ entries T bias b' = none ∧ joined V b' = false := by
  refine ⟨?_,?_,?_⟩
  · cases hp : placed V bias b' with
    | none => rfl
    | some x =>
      obtain ⟨v,hm,rfl,_⟩ := placed_inv (a := x.1) (n := x.2) hp
      exact (Pos.lt_irrefl _ (Pos.lt_trans h (oldV v hm))).elim
  · cases hp : entries T bias b' with
    | none => rfl
    | some x =>
      obtain ⟨f,hm,rfl,_⟩ := entries_inv hp
      exact (Pos.lt_irrefl _ (Pos.lt_trans h (oldT f hm))).elim
  · refine List.any_eq_false.mpr fun v hm => ?_
    show ¬ (decide (v.block = b') && v.shared) = true
    have : v.block ≠ b' := fun e => Pos.lt_irrefl _ (Pos.lt_trans h (e ▸ oldV v hm))
    rw [decide_eq_false this]
    exact Bool.false_ne_true

/-- A call of `malloc` which gives a block. -/
theorem Runs.made (r : Runs p T V D b bias depth s₀ heap H mem (.State rs m) s)
    (oldT : ∀ f ∈ T, Pos.lt f.block b) (oldV : ∀ v ∈ V, Pos.lt v.block b)
    (remote : Remote D (env T V b bias depth s₀ true))
    {x : Import} (hw : ∀ h, Extends heap h → (env T V b bias depth s₀ true).Room h →
      Waits (((env T V b bias depth s₀ true).with h).renew mem) rs m s x)
    {st tr} (one : Open.manage (ef_sig .EF_malloc) Open.allocate rs m = some (st,tr)) {t : State}
    (back : Back D depth s₀ H s t) (region : Region D H (t.regs 0).toNat (s.regs 7).toNat)
    (ready : D.ready (((t.regs 0).toNat,(s.regs 7).toNat) :: H) t.mem) :
    Runs p T V D b bias depth s₀ (put heap m.nextblock ((t.regs 0).toNat,(s.regs 7).toNat))
      (((t.regs 0).toNat,(s.regs 7).toNat) :: H) t.mem st t := by
  have good := r.good heap r.room
  obtain ⟨e,cs,h⟩ := (hw heap (Extends.refl _) r.room).entered
  obtain ⟨b',sp,v,m',ra,hs,align,hf,top,rfl,_⟩ := Open.manage_inv one
  rw [h.sp] at hs
  cases hs
  have stk : Pos.lt b m.nextblock := r.blocks.stack
  have good' := r.keeps h remote h.low back
  have own : D.owns (t.regs 0).toNat ∧ ∀ x, (t.regs 0).toNat ≤ x → x < (t.regs 0).toNat + (s.regs 7).toNat → D.owns x :=
    ⟨region.start,fun x h1 h2 => (region.inside x h1 h2).1⟩
  obtain ⟨n,hn,_,add⟩ := allocate_inv hf
  have hr := h.regs .RDI
  rw [(List.cons.inj hn).1] at hr
  have hr : s.regs 7 = n := hr
  refine ⟨good',ready,remote.room r.room stk ⟨region.positive,region.high⟩ own,?_,fun h' ext room => ?_⟩
  · rw [← hr] at add
    exact (r.blocks.added add region.new own).same rfl
  have place : h' m.nextblock = some ((t.regs 0).toNat,(s.regs 7).toNat) := ext _ _ put_self
  have ext' : Extends heap h' := fun b' x hx => ext _ _ ((put_other fun e => by
    have := r.blocks.old _ _ hx
    rw [e] at this
    exact Pos.lt_irrefl _ this).trans hx)
  obtain ⟨e',cs',hen⟩ := (hw h' ext' room).entered
  have hs := hen.sp
  rw [h.sp] at hs
  have hgood := r.good h' room
  have low' : e' ≤ depth := hen.low
  have hnat' : (s.regs rsp).toNat = (s₀.regs rsp).toNat - e' := (hen.rsp_eq hgood).2
  have same : ofs (e : Int) = ofs (e' : Int) := by injection hs
  rw [same] at top ⊢
  obtain ⟨n1,n2,n3⟩ := newer (bias := bias) oldT oldV stk
  have apart : b ≠ m.nextblock := by
    intro e
    rw [← e] at stk
    exact Pos.lt_irrefl _ stk
  refine hen.provided hgood x.result_short hf top (a := (t.regs 0).toNat) ?_ apart n2 n3 ?_
    ((BitVec.ofNat_toNat ..).trans (BitVec.setWidth_eq _)).symm back.rip back.sp back.kept
    (Runs.region remote low' hnat' back)
    (Runs.data remote low' hnat' back r.blocks ext' room hgood.fits hen.data.bounded) (good' h' room)
  · change (placed V bias _).or (h' _) = _
    rw [n1, place]
    rfl
  · intro b' a' n' o hne hp live
    have ho := hen.data.bounded _ _ _ hp _ _ _ live
    have out : ¬ ((t.regs 0).toNat ≤ a' + o ∧ a' + o < (t.regs 0).toNat + (s.regs 7).toNat) := by
      rintro ⟨h1,h2⟩
      have hin := region.inside _ h1 h2
      rcases or_inv hp with hp | ⟨_,hp⟩
      · have := remote.data _ hin.1 _ _ _ hp
        omega
      · obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (r.blocks.known _ _ _ _ (room.new _ _ hp) live)
        cases (ext' _ _ hx).symm.trans hp
        exact hin.2 ⟨_,r.blocks.live _ _ _ _ _ hx live,Nat.le_add_right _ _,by dsimp only; omega⟩
    omega

/-- A call of `free`. -/
theorem Runs.freed (r : Runs p T V D b bias depth s₀ heap H mem (.State rs m) s)
    (oldT : ∀ f ∈ T, Pos.lt f.block b) (oldV : ∀ v ∈ V, Pos.lt v.block b)
    (remote : Remote D (env T V b bias depth s₀ true))
    {x : Import} (hw : ∀ h, Extends heap h → (env T V b bias depth s₀ true).Room h →
      Waits (((env T V b bias depth s₀ true).with h).renew mem) rs m s x)
    {st tr} (one : Open.manage (ef_sig .EF_free) Open.release rs m = some (st,tr)) {t : State}
    {Q : Prop} (null : s.regs 7 = 0 → Released D depth s₀ H s t ∧ Q)
    (block : ∀ x ∈ H, (s.regs 7).toNat = x.1 → Released D depth s₀ (H.filter (·.1 ≠ x.1)) s t ∧ Q) :
    Q ∧ ∃ heap' H', Runs p T V D b bias depth s₀ heap' H' t.mem st t ∧ Back D depth s₀ H' s t := by
  have good := r.good heap r.room
  obtain ⟨e,cs,h⟩ := (hw heap (Extends.refl _) r.room).entered
  obtain ⟨b',sp,v,m',ra,hs,align,hf,top,rfl,_⟩ := Open.manage_inv one
  rw [h.sp] at hs
  cases hs
  have hr := h.regs .RDI
  -- What there is to show, for one block that ends or for none.
  have finish : ∀ {heap' : Places} {H' : List (Nat × Nat)} {b₁ n₁}, Dropped m m' b₁ n₁ → b ≠ b₁ → Heap D.owns heap' H' b m' →
      (env T V b bias depth s₀ true).Room heap' → Released D depth s₀ H' s t →
      (∀ h', Extends heap' h' → (env T V b bias depth s₀ true).Room h' → ∃ h'', Extends heap h'' ∧
        (env T V b bias depth s₀ true).Room h'' ∧
        Shrunk ((env T V b bias depth s₀ true).with h'').w m' ((env T V b bias depth s₀ true).with h').w.place) →
      v = .Vundef → Runs p T V D b bias depth s₀ heap' H' t.mem (Open.resumed (Open.outcome (ef_sig .EF_free)) v ra b (ofs (e : Int)) rs m') t := by
    intro heap' H' b₁ n₁ drop hne blocks room' rel worlds hv
    subst hv
    have good' := r.keeps h remote h.low rel.back
    refine ⟨good',rel.ready,room',blocks.same rfl,fun h' ext room => ?_⟩
    obtain ⟨h'',ext',room'',shrunk⟩ := worlds h' ext room
    obtain ⟨e',cs',hen⟩ := (hw h'' ext' room'').entered
    have hs := hen.sp
    rw [h.sp] at hs
    have hgood := r.good h'' room''
    have low' : e' ≤ depth := hen.low
    have hnat' : (s.regs rsp).toNat = (s₀.regs rsp).toNat - e' := (hen.rsp_eq hgood).2
    have same : ofs (e : Int) = ofs (e' : Int) := by injection hs
    rw [same] at top ⊢
    exact hen.released hgood x.result_short drop hne shrunk top rel.back.rip rel.back.sp rel.back.kept
      (Runs.region remote low' hnat' rel.back)
      (Runs.data remote low' hnat' rel.back blocks ext room (good' h' room).fits
        (shrunk.data (hen.data.dropped drop)).bounded) (good' h' room)
  obtain ⟨hv,⟨hn,rfl⟩ | ⟨b₁,n,hn,hl,live,drop⟩⟩ := release_inv hf
  · rw [(List.cons.inj hn).1] at hr
    obtain ⟨rel,q⟩ := null hr
    refine ⟨q,heap,H,finish (.refl m') (fun e => Pos.lt_irrefl _ (e ▸ r.blocks.stack)) r.blocks r.room rel
      (fun h' ext room => ⟨h',ext,room,.refl _ _⟩) hv,rel.back⟩
  · have hn := (List.cons.inj hn).1
    rw [hn] at hr
    have new := r.blocks.low _ _ _ _ (by decide) live
    obtain ⟨⟨a,k⟩,hx⟩ := Option.isSome_iff_exists.mp (r.blocks.known _ _ _ _ new live)
    obtain ⟨n1,_,_⟩ := newer (bias := bias) oldT oldV new
    have place : ∀ {h' : Places} {y}, h' b₁ = some y → ((env T V b bias depth s₀ true).with h').w.place b₁ = some y := by
      intro h' y hy
      change (placed V bias _).or (h' _) = _
      rw [n1, hy]
      rfl
    have range := r.room.range _ _ _ hx
    have size : n.toNat = k := header_load (by omega) (fun o lo hq => h.data.header _ _ _ (place hx) o lo hq) hl
    subst size
    have hr : s.regs 7 = BitVec.ofNat 64 a := by
      refine (hr (BitVec.ofNat 64 a) ?_).trans (BitVec.add_zero _)
      unfold World.origin
      change (if b₁ = b then _ else (((env T V b bias depth s₀ true).with heap).w.place b₁).map _) = _
      rw [if_neg fun e : b₁ = b => Pos.lt_irrefl _ (e ▸ new), place hx]
      rfl
    have hr : (s.regs 7).toNat = a := by
      rw [hr, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨rel,q⟩ := block _ (r.blocks.live _ _ _ _ _ hx live) hr
    have ended := r.blocks.finished drop hx
    refine ⟨q,_,_,finish drop (fun e => Pos.lt_irrefl _ (e ▸ new)) (r.blocks.dropped drop hx ⟨_,_,_,live⟩)
      (remote.room r.room new ⟨range.1,by omega⟩ ⟨(r.blocks.owned _ _ hx).1,fun _ _ _ => by omega⟩) rel ?_ hv,rel.back⟩
    intro h' ext room
    refine ⟨put h' b₁ (a,n.toNat),fun b' y hy => ?_,remote.room room new range (r.blocks.owned _ _ hx),fun b' => ?_⟩
    · by_cases e : b' = b₁
      · subst e
        rw [put_self, ← hx, hy]
      · rw [put_other e]
        exact ext _ _ ((put_other e).trans hy)
    · by_cases e : b' = b₁
      · subst e
        exact .inr ⟨a,n.toNat,place put_self,place (ext _ _ put_self),fun o k q hq => (ended _ _ _ hq).elim⟩
      · left
        change (placed V bias _).or (h' _) = (placed V bias _).or (put h' b₁ _ _)
        rw [put_other e]

end Calls

/-! ## The whole execution -/

theorem copy_footprint {ge : genv} {r a b' w rs m st} (h : Raw.copy ge r a b' w rs m = some st) :
    footprint (memory st) = footprint m := by
  obtain ⟨_,_,_,_,_,m',_,_,_,hs,rfl⟩ := Raw.copy_inv h
  exact Prod.ext (Mem.nextblock_storebytes _ _ _ _ _ hs) (Mem.storebytes_access _ _ _ _ _ hs)

section Follow
variable {p : Asm.program} {T : List Fn} {V : List Var} {L : Parts} {F : Service} {D : Domain} {b : LCC.Block}
  {bias depth : Nat} {s₀ : State}

/-- All correspondences are at the entry of the same function. -/
theorem Runs.waits {heap H mem rs m s} (r : Runs p T V D b bias depth s₀ heap H mem (.State rs m) s) (hl : Linked p T V)
    {b' ef} (hpc : rs .PC = .Vptr b' POfs.zero) (hfn : Genv.find_funct_ptr (Genv.globalenv p) b' = some (.External ef)) :
    ∃ x, (∀ h, Extends heap h → (env T V b bias depth s₀ true).Room h →
      Waits (((env T V b bias depth s₀ true).with h).renew mem) rs m s x) ∧ x.block = b' ∧ ef = x.ef := by
  have each : ∀ h, Extends heap h → (env T V b bias depth s₀ true).Room h →
      ∃ x, Waits (((env T V b bias depth s₀ true).with h).renew mem) rs m s x := by
    intro h ext room
    have good := r.good h room
    rcases r.arrives h ext room with ⟨f,k,l,A,e,cs,_,_,h,_⟩ | ⟨rs',m',he,h⟩ | ⟨rs',m',x,he,hw⟩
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
      exact ⟨x,hw⟩
  obtain ⟨x,hw⟩ := each heap (Extends.refl _) r.room
  have hpc' := hw.pc
  rw [hpc] at hpc'
  cases hpc'
  obtain ⟨f,hf,hx⟩ := hw.member
  refine ⟨x,fun h ext room => ?_,rfl,?_⟩
  · obtain ⟨y,hy⟩ := each h ext room
    obtain ⟨g,hg,hm⟩ := hy.member
    have e := hy.pc
    rw [hpc] at e
    cases (hl.gates f hf x hx).2.2 g hg y hm (by injection e)
    exact hy
  · have := ((r.good heap r.room).imports f hf x hx).2
    rw [hfn] at this
    cases this
    rfl

/-- Steps of the program itself, with the same machine steps for all places
    of later blocks. -/
theorem Runs.steps {heap H mem st s st'} (r : Runs p T V D b bias depth s₀ heap H mem st s) (hl : Linked p T V)
    (lists : L.Lists p T V) (hm : Match (((env T V b bias depth s₀ true).with heap).renew mem) st s)
    (foot : footprint (memory st') = footprint (memory st)) {choices : Nat → Choice}
    (all : ∀ h, Extends heap h → (env T V b bias depth s₀ true).Room h → ∃ t,
      Steps (env T V b bias depth s₀ true).Stop (fun i => (choices i).flags) s (loaded bias (addresses T st)) t ∧
        Arrives (((env T V b bias depth s₀ true).with h).renew mem) st' t) :
    ∃ t, Moves (L.Gate bias) (env T V b bias depth s₀ true).Stop choices s (loaded bias (visited T st)) E0 t ∧
      Runs p T V D b bias depth s₀ heap H mem st' t := by
  obtain ⟨t,ht,ha⟩ := together (R := (env T V b bias depth s₀ true).Room) r.room all
  refine ⟨t,?_,⟨r.good,r.ready,r.room,r.blocks.same foot,ha⟩⟩
  unfold visited
  rw [show gates T st = [] from gates_matched (r.good heap r.room) hm, List.append_nil]
  exact .of_steps ht (not_gate hl lists)

theorem Back.same (D : Domain) (depth : Nat) (s₀ : State) (H : List (Nat × Nat)) (s : State) {mm : Machine.Mem}
    (h : mm = s.mem) : ∃ t : State, t.mem = mm ∧ Back D depth s₀ H s t := by
  generalize hr : BitVec.ofNat 64 (read s.mem (s.regs rsp).toNat 8) = ra
  refine ⟨⟨ra,fun q => if q = rsp then s.regs rsp + 8 else s.regs q,s.flags,mm,s.xmm⟩,rfl,hr.symm,?_,?_,?_⟩
  · exact if_pos (c := rsp = rsp) (e := s.regs rsp) rfl
  · exact fun q hq => if_neg (by rintro rfl; exact absurd hq (by decide))
  · exact fun a _ _ => congrFun h a

/-- The kinds of functions that a call may reach. -/
def Reaches (F : Service) (x : Import) (rs : regset) (m : LCC.Mem) (st' : Asm.State) (t : Trace) : Prop :=
  (∃ name sg, Open.foreign x.ef = some (name,sg) ∧ F.call name sg rs m = some (st',t)) ∨
  (∃ bf sg, Open.helper x.ef = some (bf,sg) ∧ Open.assist bf sg rs m = some (st',t)) ∨
  ∃ sg f, Open.manager x.ef = some (sg,f) ∧ Open.manage sg f rs m = some (st',t)

/-- A step of the whole execution. -/
def Goes (L : Parts) (p : Asm.program) (T : List Fn) (V : List Var) (D : Domain) (b : LCC.Block) (bias depth : Nat) (s₀ : State)
    (mem : Machine.Mem) (choices : Nat → Choice) (s : State) (ws : List Word) (t : Trace) (st' : Asm.State) : Prop :=
  ∃ heap' H' mem' t', Moves (L.Gate bias) (env T V b bias depth s₀ true).Stop choices s ws t t' ∧
    Runs p T V D b bias depth s₀ heap' H' mem' st' t' ∧
    ∀ a, a < (s₀.regs rsp).toNat - depth ∨ (s₀.regs rsp).toNat ≤ a →
      (env T V b bias depth s₀ true).w.Free a → ¬ D.owns a → mem' a = mem a

theorem Runs.helped {heap H mem rs m s st' t} (r : Runs p T V D b bias depth s₀ heap H mem (.State rs m) s) (hl : Linked p T V)
    (lists : L.Lists p T V) (remote : Remote D (env T V b bias depth s₀ true)) {x : Import}
    (hw : ∀ h, Extends heap h → (env T V b bias depth s₀ true).Room h →
      Waits (((env T V b bias depth s₀ true).with h).renew mem) rs m s x) {k} (hk : x.helper = some k)
    (ready : ∀ k, x.helper = some k → k.path rs ≠ []) (hcall : Reaches F x rs m st' t) {choices : Nat → Choice} :
    Goes L p T V D b bias depth s₀ mem choices s (loaded bias (entrance x rs)) t st' := by
  have hw₀ := hw heap (Extends.refl _) r.room
  obtain ⟨f,hf,hx⟩ := hw₀.member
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
  rcases hcall with ⟨name,sg,h₁,_⟩ | ⟨bf,sg,h₁,ans⟩ | ⟨_,_,h₁,_⟩
  · rw [ef] at h₁
    simp only [Open.foreign, lookup] at h₁
    cases h₁
  rotate_left
  · rw [ef] at h₁
    cases h₁
  obtain ⟨t',ht,hP⟩ := together (R := (env T V b bias depth s₀ true).Room) (heap := heap) r.room
    (stop := (env T V b bias depth s₀ true).Stop) (choices := fun i => (choices i).flags) (s := s)
    (ws := (k.path rs).map fun n => BitVec.ofNat 64 (bias + (x.addr + n)))
    (P := fun h t' => t = E0 ∧ t'.mem = s.mem ∧
      Arrives (((env T V b bias depth s₀ true).with h).renew t'.mem) st' t') fun h ext room => by
        obtain ⟨t',e,ht,hm,_,ha⟩ := (hw h ext room).assisted (r.good h room) hk sound (ready k hk) h₁ ans
          fun i => (choices i).flags
        exact ⟨t',ht,e,hm,ha⟩
  obtain ⟨rfl,hmem,_⟩ := hP heap (Extends.refl _) r.room
  obtain ⟨e,cs,hen⟩ := hw₀.entered
  obtain ⟨_,_,_,_,_,_,hs',_,_,_,_,_,_,_,rfl⟩ := Open.respond_inv ans
  obtain ⟨t'',hm,back⟩ := Back.same D depth s₀ H s hmem
  have keeps := r.keeps hen remote hen.low back
  have others := r.others hen back
  rw [hm] at keeps others
  refine ⟨heap,H,t'.mem,t',.of_steps ?_ (helper_not_gate hl lists hf hx hk),
    ⟨keeps,?_,r.room,r.blocks.same rfl,fun h ext room => (hP h ext room).2.2⟩,others⟩
  · unfold entrance loaded
    rw [hk]
    dsimp only
    rw [List.map_map]
    exact ht
  · refine D.only _ _ _ (fun a ha hn => ?_) r.ready
    have := remote.stack a ha
    change a < (s₀.regs rsp).toNat - depth ∨ (s₀.regs rsp).toNat + 8 ≤ a at this
    exact (congrFun hmem a).trans (r.fresh hen (by omega) (remote.data a ha) hn)

theorem Runs.entered {heap H mem rs m s st' t} (r : Runs p T V D b bias depth s₀ heap H mem (.State rs m) s)
    (oldT : ∀ f ∈ T, Pos.lt f.block b) (oldV : ∀ v ∈ V, Pos.lt v.block b)
    (lists : L.Lists p T V) (still : L.fixed → bias = 0) (aligned : (s₀.regs rsp).toNat % 16 = 8)
    (remote : Remote D (env T V b bias depth s₀ true)) {x : Import}
    (hw : ∀ h, Extends heap h → (env T V b bias depth s₀ true).Room h →
      Waits (((env T V b bias depth s₀ true).with h).renew mem) rs m s x) (hk : x.helper = none)
    (hcall : Reaches F x rs m st' t) {choices : Nat → Choice} (obeys : Obeys F L D bias depth s₀ (choices 0).call)
    (hl : Linked p T V) (sound : F.Sound T V (Genv.globalenv p) (.State rs m)) :
    Goes L p T V D b bias depth s₀ mem choices s (loaded bias (entrance x rs)) t st' ∨
      Starved L bias (env T V b bias depth s₀ true).Stop choices s (loaded bias (entrance x rs)) t := by
  have hw₀ := hw heap (Extends.refl _) r.room
  obtain ⟨f,hf,hx⟩ := hw₀.member
  have hent : entrance x rs = [x.addr] := by
    unfold entrance
    rw [hk]
  rw [hent]
  have gate := (lists.gate _ _ _).mpr ⟨f,hf,x,hx,hk,rfl,rfl,rfl⟩
  have hg : L.Gate bias s.rip := ⟨x.addr,_,_,gate,hw₀.rip⟩
  obtain ⟨e,cs,hen⟩ := hw₀.entered
  have go := r.go hen
  have moves : ∀ {t}, ((choices 0).call s).2 = t →
      Moves (L.Gate bias) (env T V b bias depth s₀ true).Stop choices s (loaded bias [x.addr]) t ((choices 0).call s).1 := by
    rintro _ rfl
    have := Moves.call (stop := (env T V b bias depth s₀ true).Stop) go hg (Moves.nil (choices := fun i => choices (i+1)))
    rw [E0_right, hw₀.rip] at this
    exact this
  have granted : ∀ {sg g}, Open.manage sg g rs m = some (st',t) → sg.sig_cc.cc_vararg = none →
      Granted D bias depth s₀ H s x.addr sg := by
    intro sg g ans hsg
    obtain ⟨_,_,_,_,_,hs,align,_⟩ := Open.manage_inv ans
    rw [hen.sp] at hs
    cases hs
    exact r.granted remote hw₀.rip hen aligned align fun h => by rw [hsg] at h; exact nomatch h
  by_cases h1 : x.name = "malloc"
  · have ef : x.ef = .EF_malloc := by
      unfold Import.ef
      rw [hk, h1]
      rfl
    unfold Reaches at hcall
    rw [ef] at hcall
    rcases hcall with ⟨_,_,h₁,_⟩ | ⟨_,_,h₁,_⟩ | ⟨_,_,h₁,ans⟩
    · cases h₁
    · cases h₁
    cases h₁
    rw [h1] at gate
    obtain ⟨prov,events⟩ := obeys.malloc _ _ gate H s (granted ans rfl)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := Open.manage_inv ans
    rcases prov.block with ⟨hz,_⟩ | ⟨region,ready⟩
    · exact .inr ⟨[],_,E0,E0,s,rfl,rfl,.nil,go,⟨_,_,gate,hw₀.rip⟩,hz⟩
    · exact .inl ⟨_,_,_,_,moves events,r.made oldT oldV remote hw ans prov.back region ready,r.others hen prov.back⟩
  by_cases h2 : x.name = "free"
  · have ef : x.ef = .EF_free := by
      unfold Import.ef
      rw [hk, h2]
      rfl
    unfold Reaches at hcall
    rw [ef] at hcall
    rcases hcall with ⟨_,_,h₁,_⟩ | ⟨_,_,h₁,_⟩ | ⟨_,_,h₁,ans⟩
    · cases h₁
    · cases h₁
    cases h₁
    rw [h2] at gate
    obtain ⟨null,block⟩ := obeys.free _ _ gate H s (granted ans rfl)
    obtain ⟨events,heap',H',hr,back⟩ := r.freed oldT oldV remote hw ans null block
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := Open.manage_inv ans
    exact .inl ⟨_,_,_,_,moves events,hr,r.others hen back⟩
  · have ef : x.ef = .EF_external x.name x.sig := by
      unfold Import.ef
      rw [hk]
      simp only [Option.isSome_none, Bool.false_eq_true, if_false, h1, h2]
    unfold Reaches at hcall
    rw [ef] at hcall
    rcases hcall with ⟨_,_,h₁,ans⟩ | ⟨_,_,h₁,_⟩ | ⟨_,_,h₁,_⟩
    rotate_left
    · cases h₁
    · cases h₁
    cases h₁
    have plain : managing x.name = false := by simp [managing, h1, h2]
    cases F with
    | reads F =>
      obtain ⟨events,hr,others⟩ := r.called lists still aligned remote hw hk plain ans obeys
      exact .inl ⟨_,_,_,_,moves events,hr,others⟩
    | writes W =>
      have foreign : Open.entered (Genv.globalenv p) rs = some (x.name,x.sig) := by
        refine Open.entered_iff.mpr ⟨x.block,_,hw₀.pc,((r.good heap r.room).imports f hf x hx).2,?_⟩
        rw [ef]
        rfl
      obtain ⟨events,hr,others⟩ := r.wrote hl lists still aligned remote hw hk plain ans foreign sound obeys
      exact .inl ⟨_,_,_,_,moves events,hr,others⟩

theorem Runs.step {heap H mem st s st' t} (r : Runs p T V D b bias depth s₀ heap H mem st s) (hl : Linked p T V)
    (oldT : ∀ f ∈ T, Pos.lt f.block b) (oldV : ∀ v ∈ V, Pos.lt v.block b)
    (lists : L.Lists p T V) (still : L.fixed → bias = 0) (aligned : (s₀.regs rsp).toNat % 16 = 8)
    (remote : Remote D (env T V b bias depth s₀ true)) {M : Raw.Marks} (marks : Marked T M)
    (one : F.tick M (Genv.globalenv p) st = some (st',t))
    (deep : (env T V b bias depth s₀ true).Deep st) (next : (env T V b bias depth s₀ true).Deep st')
    (guard : Guard T V (Genv.globalenv p) st true ∧ Prepared T st ∧ F.Sound T V (Genv.globalenv p) st) {choices : Nat → Choice}
    (obeys : Obeys F L D bias depth s₀ (choices 0).call) :
    Goes L p T V D b bias depth s₀ mem choices s (loaded bias (visited T st)) t st' ∨
    Starved L bias (env T V b bias depth s₀ true).Stop choices s (loaded bias (visited T st)) t := by
  have good := r.good heap r.room
  have arr := r.arrives heap (Extends.refl _) r.room
  cases st with
  | State rs m =>
  -- A step of the program itself, or a call.
  have which : Goes L p T V D b bias depth s₀ mem choices s (loaded bias (visited T (.State rs m))) t st' ∨
      ((∃ name sg, Open.entered (Genv.globalenv p) rs = some (name,sg) ∧ F.call name sg rs m = some (st',t)) ∨
      (∃ f sg, Open.assisted (Genv.globalenv p) rs = some (f,sg) ∧ Open.assist f sg rs m = some (st',t)) ∨
      ∃ sg f, Open.managed (Genv.globalenv p) rs = some (sg,f) ∧ Open.manage sg f rs m = some (st',t)) := by
    rcases Service.tick_inv one with ⟨f,one,same⟩ | hcall
    rotate_left
    · exact .inr (.inl hcall)
    cases hcopy : Raw.copyAt M (Genv.globalenv p) rs with
    | some c =>
      obtain ⟨x,a,b',w⟩ := c
      obtain ⟨y,hx,he⟩ := Option.map_eq_some_iff.mp (show (Raw.copy _ x a b' w rs m).map (·,E0) = _ by
        rw [← one, Raw.tick, hcopy])
      cases he
      obtain ⟨_,_,_,_,_,hpc,_,hfn,_⟩ := Raw.copyAt_some hcopy
      obtain ⟨t',ht,ha⟩ := r.steps hl lists (choices := choices) (arr.internal good hpc hfn) (copy_footprint hx)
        fun h ext room => ((r.arrives h ext room).internal (r.good h room) hpc hfn).copied (r.good h room) hl.lengths marks
          hcopy hx deep guard.1 _
      exact .inl ⟨heap,H,mem,t',ht,ha,fun _ _ _ _ => rfl⟩
    | none =>
    rw [Raw.tick_open hcopy] at one
    rcases Open.tick_inv one with ⟨closed,rfl⟩ | hcall
    · have unmarked : Unmarked T (.State rs m) := by
        obtain ⟨f,k,l,A,e,cs,hline,hA,h,_⟩ := arr.matched good closed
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
      have foot : footprint (memory st') = footprint m := by
        cases st'
        exact step_footprint (t := E0) ⟨rfl,closed⟩
      obtain ⟨t',ht,ha⟩ := r.steps hl lists (choices := choices) (arr.matched good closed) foot
        fun h ext room => ((r.arrives h ext room).matched (r.good h room) closed).advance (r.good h room) hl.lengths closed
          deep next guard.1 unmarked _
      exact .inl ⟨heap,H,mem,t',ht,ha,fun _ _ _ _ => rfl⟩
    · refine .inr (hcall.imp_left ?_)
      rintro ⟨name,sg,hen,ans⟩
      exact ⟨name,sg,hen,by rw [same _ _ hen]; exact ans⟩
  rcases which with go | hcall
  · exact .inl go
  obtain ⟨b',ef,hpc,hfn⟩ : ∃ b' ef, rs .PC = .Vptr b' POfs.zero ∧
      Genv.find_funct_ptr (Genv.globalenv p) b' = some (.External ef) := by
    rcases hcall with ⟨_,_,hen,_⟩ | ⟨_,_,hen,_⟩ | ⟨_,_,hen,_⟩
    · obtain ⟨b',ef,hpc,hfn,_⟩ := Open.entered_iff.mp hen
      exact ⟨b',ef,hpc,hfn⟩
    · obtain ⟨b',ef,hpc,hfn,_⟩ := Open.assisted_iff.mp hen
      exact ⟨b',ef,hpc,hfn⟩
    · obtain ⟨b',ef,hpc,hfn,_⟩ := Open.managed_iff.mp hen
      exact ⟨b',ef,hpc,hfn⟩
  obtain ⟨x,hw,rfl,rfl⟩ := r.waits hl hpc hfn
  have hw₀ := hw heap (Extends.refl _) r.room
  obtain ⟨f,hf,hx⟩ := hw₀.member
  rw [waits_visited hl rfl good hw₀]
  -- Which function it is.
  have hcall : Reaches F x rs m st' t := by
    refine hcall.imp ?_ (Or.imp ?_ ?_)
    · rintro ⟨name,sg,hen,ans⟩
      obtain ⟨b₁,ef₁,hpc₁,hfn₁,h₁⟩ := Open.entered_iff.mp hen
      cases hpc.symm.trans hpc₁
      cases hfn.symm.trans hfn₁
      exact ⟨name,sg,h₁,ans⟩
    · rintro ⟨name,sg,hen,ans⟩
      obtain ⟨b₁,ef₁,hpc₁,hfn₁,h₁⟩ := Open.assisted_iff.mp hen
      cases hpc.symm.trans hpc₁
      cases hfn.symm.trans hfn₁
      exact ⟨name,sg,h₁,ans⟩
    · rintro ⟨name,sg,hen,ans⟩
      obtain ⟨b₁,ef₁,hpc₁,hfn₁,h₁⟩ := Open.managed_iff.mp hen
      cases hpc.symm.trans hpc₁
      cases hfn.symm.trans hfn₁
      exact ⟨name,sg,h₁,ans⟩
  cases hk : x.helper with
  | some k => exact .inl (r.helped hl lists remote hw hk (guard.2.1 f hf x hx hpc) hcall)
  | none => exact r.entered oldT oldV lists still aligned remote hw hk hcall obeys hl guard.2.2

theorem Path.follow (hl : Linked p T V) (oldT : ∀ f ∈ T, Pos.lt f.block b) (oldV : ∀ v ∈ V, Pos.lt v.block b)
    (lists : L.Lists p T V) (still : L.fixed → bias = 0) (aligned : (s₀.regs rsp).toNat % 16 = 8)
    (remote : Remote D (env T V b bias depth s₀ true)) {st sts tr u}
    {M : Raw.Marks} (marks : Marked T M) (path : Path F M (Genv.globalenv p) st sts tr u) :
    ∀ {heap H mem s}, Runs p T V D b bias depth s₀ heap H mem st s →
      (∀ x ∈ sts, (env T V b bias depth s₀ true).Deep x) → (env T V b bias depth s₀ true).Deep u →
      (∀ x ∈ sts, Guard T V (Genv.globalenv p) x true ∧ Prepared T x ∧ F.Sound T V (Genv.globalenv p) x) →
      ∀ choices : Nat → Choice, (∀ i, Obeys F L D bias depth s₀ (choices i).call) →
        (∃ heap' H' mem' t,
          Moves (L.Gate bias) (env T V b bias depth s₀ true).Stop choices s (loaded bias (trace T sts)) tr t ∧
          Runs p T V D b bias depth s₀ heap' H' mem' u t ∧
          ∀ a, a < (s₀.regs rsp).toNat - depth ∨ (s₀.regs rsp).toNat ≤ a →
            (env T V b bias depth s₀ true).w.Free a → ¬ D.owns a → mem' a = mem a) ∨
        Starved L bias (env T V b bias depth s₀ true).Stop choices s (loaded bias (trace T sts)) tr := by
  induction path with
  | nil => exact fun r _ _ _ _ _ => .inl ⟨_,_,_,_,.nil,r,fun _ _ _ _ => rfl⟩
  | @cons st st' sts t tr u one rest ih =>
    intro heap H mem s r deep last guard choices obeys
    have next : (env T V b bias depth s₀ true).Deep st' := by
      cases rest with
      | nil => exact last
      | cons => exact deep _ (.tail _ (.head _))
    have split : loaded bias (trace T (st :: sts)) = loaded bias (visited T st) ++ loaded bias (trace T sts) := by
      rw [← loaded_append]
      rfl
    rw [split]
    rcases r.step hl oldT oldV lists still aligned remote marks one (deep _ (.head _)) next (guard _ (.head _)) (obeys 0) with
      ⟨heap',H',mem',t',hm,hr,hmem⟩ | none
    · rcases ih hr (fun x hx => deep x (.tail _ hx)) last (fun x hx => guard x (.tail _ hx))
        (fun i => choices (i + (loaded bias (visited T st)).length)) (fun i => obeys _) with
        ⟨heap'',H'',mem'',v,hv,hu,hmem'⟩ | none
      · exact .inl ⟨heap'',H'',mem'',v,hm.append hv,hu,fun a h1 h2 h3 => (hmem' a h1 h2 h3).trans (hmem a h1 h2 h3)⟩
      · exact .inr (Starved.append hm none)
    · obtain ⟨xs,ys,t₁,t₂,s',e,rfl,h1,h2,h3,h4⟩ := none
      exact .inr ⟨xs,ys ++ loaded bias (trace T sts),t₁,t₂ ** tr,s',by rw [e, List.append_assoc],Eapp_assoc ..,h1,h2,h3,h4⟩

end Follow

/-- A complete Asm path fixes the outcome of every caller and all external
    functions which have the meaning. -/
theorem Path.answers {p : Asm.program} {T V} {L : Parts} (lists : L.Lists p T V) (hl : Linked p T V) (whole : Whole p V)
    {F : Service} {depth : Nat} {st sts tr sf n} (hs : start p = some st)
    {H : Raw.Marks} (marks : Marked T H) (path : Path F H (Genv.globalenv p) st sts tr sf) {stk : LCC.Block} (exit : exitAt stk sf = some n) (hd : Enough F p depth H)
    (safe : Safe F p T V H) : Answers F L depth (trace T sts) tr n := by
  intro bias s caller D fits choices obeys
  have entry := (lists.caller.mp caller).2
  obtain ⟨b,⟨m,rfl,hnext,positive⟩,hb,hv,begin⟩ := hl.begins_with entry hd.limit hs (full := true) fun _ => whole
  have remote : Remote D (env T V b bias depth s true) := .of_fits lists caller fits
  have none : (env T V b bias depth s true).Room fun _ => none := .none _
  have blocks : Heap D.owns (fun _ => Option.none) [] b m := by
    refine ⟨?_,nofun,fun b' o k q hb' hq => ?_,fun b' o k q lo hq => ?_,fun b' o k q hq => ?_,nofun,nofun,nofun,nofun,nofun⟩
    · rw [← hnext]
      exact Pos.lt_succ _
    · have h2 : Pos.lt b' m.nextblock := Mem.perm_valid_block _ _ _ _ _ hq
      rw [← hnext] at h2
      rcases Pos.lt_succ_inv h2 with h2 | h2
      · exact (Pos.lt_irrefl _ (Pos.lt_trans hb' h2)).elim
      · exact (Pos.lt_irrefl _ (h2 ▸ hb')).elim
    · have := positive _ _ _ _ hq
      omega
    · have := positive _ _ _ _ hq
      omega
  have r : Runs p T V D b bias depth s (fun _ => Option.none) [] s.mem
      (.State (entryRegs p (.Vptr b (ofs 0)) .Vundef) m) s :=
    ⟨fun h room => (begin h room).1,fits.ready,none,blocks,fun h _ room => .inl (begin h room).2⟩
  rw [← env_stop (T := T) (V := V) (b := b) (bias := bias) (depth := depth) (full := true)]
  refine (path.follow hl hb hv lists caller.still fits.aligned remote marks r (hd.deep hs path rfl) (exit_deep exit)
    (fun x hx => safe x (path.reached hs x hx)) choices obeys).imp_left ?_
  rintro ⟨heap,H',mem',t,ht,r',hmem⟩
  have good := r'.good heap r'.room
  have done : ∃ rs' m', sf = .State rs' m' ∧ Done (((env T V b bias depth s true).with heap).renew mem') rs' m' t ∧
      rs' (.IR .RAX) = .Vint n := by
    cases sf with
    | State rs' m' =>
    obtain ⟨hpc,hax,_⟩ := exitAt_iff.mp exit
    rcases r'.arrives heap (Extends.refl _) r'.room with ⟨f,k,l,A,e,cs,_,_,h,_⟩ | ⟨rs₁,m₁,he,h⟩ | ⟨rs₁,m₁,x,he,h⟩
    · rw [h.pc] at hpc
      exact nomatch hpc
    · cases he
      exact ⟨_,_,rfl,h,hax⟩
    · cases he
      rw [h.pc] at hpc
      exact nomatch hpc
  obtain ⟨rs',m',rfl,h,hax⟩ := done
  have own := lists.owned (bias := bias) caller.still
  have free : ∀ a, ¬ L.Owned bias a → (env T V b bias depth s true).w.Free a := by
    intro a ha b' x n hp
    rw [← own] at ha
    obtain ⟨v,hv,_,rfl,rfl⟩ := placed_inv hp
    have : ¬ (bias + v.addr ≤ a ∧ a < bias + v.addr + v.size) := fun h => ha ⟨v,hv,h⟩
    omega
  have sp : Popped s t := by
    have := h.stop
    change (env T V b bias depth s true).Stop t at this
    rwa [env_stop] at this
  have hv := h.regs .RAX
  rw [hax] at hv
  refine ⟨t,ht.finish h.stop,hv,?_,sp,h.kept,fun a h1 h2 => ?_⟩
  · refine h.rip.trans (congrArg _ (read_congr fun i hi => ?_))
    change mem' ((s.regs rsp).toNat + i) = s.mem ((s.regs rsp).toNat + i)
    refine hmem _ (.inr (Nat.le_add_right _ _)) (fun b' x n hp => ?_) fun ho => ?_
    · have := entry.clear
      obtain ⟨v,hv,_,rfl,rfl⟩ := placed_inv hp
      have := entry.clear v hv
      omega
    · have := fits.stack _ ho
      omega
  · rw [not_or] at h2
    refine (h.outside a h1 fun b' x n hp => ?_).trans (hmem a h1 (free a h2.1) h2.2)
    rcases or_inv hp with hp | ⟨_,hp⟩
    · exact free a h2.1 _ _ _ hp
    · have : ¬ (x ≤ a ∧ a < x + n) := fun h => h2.2 ((r'.blocks.owned _ _ hp).2 a h.1 h.2)
      omega

theorem terminates_path {F : Service} {H : Raw.Marks} {p : Asm.program} {tr : Trace} {n : Int32}
    (h : ProgramBehaves (F.semantics H p) (.Terminates tr n)) :
    ∃ st sts sf, start p = some st ∧ Path F H (Genv.globalenv p) st sts tr sf ∧
      exitAt (Genv.globalenv p).genv_next sf = some n := by
  have key : ∃ st sf, start p = some st ∧ Smallstep.Star (F.Step H) (Genv.globalenv p) st tr sf ∧
      exitAt (Genv.globalenv p).genv_next sf = some n := by
    cases F <;>
    · cases h with
      | program_runs st _ hi hb =>
        cases hb with
        | state_terminates _ sf _ hs hf => exact ⟨st,sf,hi,hs,hf⟩
  obtain ⟨st,sf,hi,hs,hf⟩ := key
  obtain ⟨sts,hp⟩ := Path.of_star hs
  exact ⟨st,sts,sf,hi,hp,hf⟩

/-- The behavior of the expanded program may be established in any way, for
    instance by the compiler's correctness. -/
theorem terminates {p : Asm.program} {T V} {L : Parts} (lists : L.Lists p T V) (hl : Linked p T V) (whole : Whole p V)
    {F : Service} {H : Raw.Marks} (marks : Marked T H) {tr : Trace} {n : Int32} {depth : Nat}
    (hb : ProgramBehaves (F.semantics H p) (.Terminates tr n)) (hd : Enough F p depth H)
    (safe : Safe F p T V H) : ∃ pcs, Answers F L depth pcs tr n := by
  obtain ⟨st,sts,sf,hs,hp,hx⟩ := terminates_path hb
  exact ⟨_,hp.answers lists hl whole hs marks hx hd safe⟩

/-! ## An evaluator for depth and guarded lines -/

/-- The largest distance of RSP during a complete execution whose states all
    pass a test. -/
def measure (ok : Asm.State → Bool) (F : Service) (H : Raw.Marks) (ge : genv) : Nat → Asm.State → Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, st, d =>
    if ok st then
      match F.tick H ge st with
      | none => some (max d (used st))
      | some (st',_) => measure ok F H ge fuel (tidy st') (max d (used st))
    else none

theorem measure_congr {ok : Asm.State → Bool} {F : Service} {H K : Raw.Marks} {ge : genv}
    (h : ∀ rs, Raw.copyAt H ge rs = Raw.copyAt K ge rs) : ∀ {fuel st d}, measure ok F H ge fuel st d = measure ok F K ge fuel st d := by
  have : F.tick H ge = F.tick K ge := Service.tick_congr h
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

def survey (ok : Asm.State → Bool) (F : Service) (p : Asm.program) (fuel : Nat) (H : Raw.Marks := Raw.nowhere) :
    Option Nat := do
  let st ← start p
  let d ← measure ok F H (Genv.globalenv p) fuel st 0
  if (d : Int) ≤ outer then some d else none

private theorem measure_sound {ok : Asm.State → Bool} {F : Service} {H : Raw.Marks} {ge : genv} {fuel st c d}
    (h : measure ok F H ge fuel st c = some d) :
    c ≤ d ∧ ∀ {t : Trace} {u}, Smallstep.Star (F.Step H) ge st t u → used u ≤ d ∧ ok u = true := by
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
      | step one => rw [Service.Step, hn] at one; exact nomatch one
    · next st' _ hn =>
      obtain ⟨hd,hr⟩ := ih h
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) hd,fun hs => ?_⟩
      cases hs with
      | refl => exact ⟨Nat.le_trans (Nat.le_max_right _ _) hd,hok⟩
      | step one rest =>
        rw [Service.Step, hn] at one
        cases one
        rw [tidy_eq] at hr
        exact hr rest

theorem survey_sound {ok : Asm.State → Bool} {F : Service} {H : Raw.Marks} {p : Asm.program} {fuel d}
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
def passes (F : Service) (T : List Fn) (V : List Var) (ge : genv) (st : Asm.State) : Bool :=
  guarded T V ge st true && prepared T st && F.sound T V ge st

theorem survey_safe {F : Service} {H : Raw.Marks} {p : Asm.program} {T V fuel d}
    (h : survey (passes F T V (Genv.globalenv p)) F p fuel H = some d) : Enough F p d H ∧ Safe F p T V H :=
  ⟨(survey_sound h).1,fun st hs => by
    obtain ⟨h1,h3⟩ := Bool.and_eq_true_iff.mp ((survey_sound h).2 st hs)
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h1
    exact ⟨guarded_sound h1,prepared_sound h2,Service.sound_sound h3⟩⟩

end LCC.Binary.Calls.External
