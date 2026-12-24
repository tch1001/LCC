/- Machine execution with external functions, which are reached at fixed
   addresses and act in one step, and what they are trusted for. The
   contract speaks about machine states. The meaning which the expanded Asm
   gives to a function enters only through the bytes that both can see. -/
import LCC.X86.Binary.Calls.Caller
import LCC.X86.AsmexpandProof.External

namespace LCC.Binary.Calls

open Asm AsmexpandProof
open AsmexpandProof.Open (Meaning places)

/-- What is left open in one dynamic step: undefined flags, and the state and
    events when an external function entered in a given state returns. -/
structure Choice where
  flags : Flags
  call : State → State × Trace

/-- Execution up to the first state satisfying `stop`, with the addresses of
    all instructions of the program and of all entries of external functions,
    and with the visible events. -/
inductive Exec (gate : Word → Prop) (stop : State → Prop) :
    (Nat → Choice) → State → List Word → Trace → State → Prop
  | done {choices s} (h : stop s) : Exec gate stop choices s [] E0 s
  | step {choices s t pcs tr u} (go : ¬ stop s) (here : ¬ gate s.rip) (one : step (choices 0).flags s = some t)
      (rest : Exec gate stop (fun i => choices (i+1)) t pcs tr u) : Exec gate stop choices s (s.rip :: pcs) tr u
  | call {choices s pcs tr u} (go : ¬ stop s) (here : gate s.rip)
      (rest : Exec gate stop (fun i => choices (i+1)) ((choices 0).call s).1 pcs tr u) :
      Exec gate stop choices s (s.rip :: pcs) (((choices 0).call s).2 ** tr) u

theorem Exec.unique {gate stop choices s pcs tr t pcs' tr' t'} (a : Exec gate stop choices s pcs tr t)
    (b : Exec gate stop choices s pcs' tr' t') : pcs = pcs' ∧ tr = tr' ∧ t = t' := by
  induction a generalizing pcs' tr' t' with
  | done h =>
    cases b with
    | done => exact ⟨rfl,rfl,rfl⟩
    | step go => exact (go h).elim
    | call go => exact (go h).elim
  | step go here one _ ih =>
    cases b with
    | done h => exact (go h).elim
    | step _ _ one' rest =>
      cases Option.some.inj (one.symm.trans one')
      obtain ⟨rfl,rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl,rfl⟩
    | call _ here' => exact (here here').elim
  | call go here _ ih =>
    cases b with
    | done h => exact (go h).elim
    | step _ here' => exact (here' here).elim
    | call _ _ rest =>
      obtain ⟨rfl,rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl,rfl⟩

/-- Execution without a stopping condition. -/
inductive Moves (gate : Word → Prop) (stop : State → Prop) :
    (Nat → Choice) → State → List Word → Trace → State → Prop
  | nil {choices s} : Moves gate stop choices s [] E0 s
  | step {choices s t pcs tr u} (go : ¬ stop s) (here : ¬ gate s.rip) (one : step (choices 0).flags s = some t)
      (rest : Moves gate stop (fun i => choices (i+1)) t pcs tr u) : Moves gate stop choices s (s.rip :: pcs) tr u
  | call {choices s pcs tr u} (go : ¬ stop s) (here : gate s.rip)
      (rest : Moves gate stop (fun i => choices (i+1)) ((choices 0).call s).1 pcs tr u) :
      Moves gate stop choices s (s.rip :: pcs) (((choices 0).call s).2 ** tr) u

theorem Moves.append {gate stop choices s xs tr t ys tr' u} (a : Moves gate stop choices s xs tr t)
    (b : Moves gate stop (fun i => choices (i + xs.length)) t ys tr' u) :
    Moves gate stop choices s (xs ++ ys) (tr ** tr') u := by
  induction a with
  | nil => exact b
  | step go here one _ ih =>
    refine .step go here one (ih ?_)
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using b
  | call go here _ ih =>
    rw [Eapp_assoc]
    refine .call go here (ih ?_)
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using b

theorem Moves.finish {gate stop choices s xs tr t} (a : Moves gate stop choices s xs tr t) (h : stop t) :
    Exec gate stop choices s xs tr t := by
  induction a with
  | nil => exact .done h
  | step go here one _ ih => exact .step go here one (ih h)
  | call go here _ ih => exact .call go here (ih h)

/-- Steps of the program alone. -/
theorem Moves.of_steps {gate : Word → Prop} {stop} : ∀ {pcs : List Word} {choices : Nat → Choice} {s t},
    Steps stop (fun i => (choices i).flags) s pcs t → (∀ w ∈ pcs, ¬ gate w) → Moves gate stop choices s pcs E0 t := by
  intro pcs
  induction pcs with
  | nil =>
    intro choices s t h _
    cases h
    exact .nil
  | cons w pcs ih =>
    intro choices s t h apart
    cases h with
    | cons go one rest => exact .step go (apart _ (.head _)) one (ih rest fun w hw => apart w (.tail _ hw))

/-! ## The contract -/

/-- Memory which belongs to the external functions, and what has to hold
    there for them to work, such as the contents of the linkage table. -/
structure Domain where
  owns : Nat → Prop
  ready : Machine.Mem → Prop
  only : ∀ mm mm', (∀ a, owns a → mm' a = mm a) → ready mm → ready mm'

/-- The domain is apart from the program, the stack region and the caller's
    return address. The stack pointer is aligned as the ABI requires. -/
structure Domain.Fits (D : Domain) (L : Parts) (bias depth : Nat) (s : State) : Prop where
  ready : D.ready s.mem
  stack : ∀ x, D.owns x → x < (s.regs rsp).toNat - depth ∨ (s.regs rsp).toNat + 8 ≤ x
  code : ∀ x a xs, D.owns x → L.code a xs → x < bias + a ∨ bias + a + xs.length ≤ x
  data : ∀ x, D.owns x → ¬ L.Owned bias x
  aligned : (s.regs rsp).toNat % 16 = 8

/-- A word holds a number. The low half counts for 32-bit ones. Nothing is said about pointers. -/
def Shows : Val → Word → Prop
  | .Vundef, _ => True
  | .Vint n, x => low x = n
  | .Vlong n, x => x = n
  | .Vptr _ _, _ => True
  | .Vfloat f, x => x = Float.to_bits f
  | .Vsingle f, x => low x = Float32'.to_bits f

/-- An abstract view of argument words and of visible memory: numbers agree,
    and every defined byte at a constant distance from a pointer argument is
    visible and agrees. -/
structure Seen (visible : Nat → Prop) (mm : Machine.Mem) (vs : List Val) (ws : List Word) (m : LCC.Mem) : Prop where
  length : vs.length = ws.length
  numbers : ∀ x ∈ vs.zip ws, Shows x.1 x.2
  bytes : ∀ b o w, (Val.Vptr b o,w) ∈ vs.zip ws → ∀ (i : Word) c,
    Mem.loadbytes m b (POfs.unsigned (POfs.add o i)) 1 = some [.Byte c] →
      visible (w + i).toNat ∧ mm (w + i).toNat = c.toNat

/-- What the program grants at each call. `s₀` is the state at its start. -/
structure Granted (D : Domain) (bias depth : Nat) (s₀ s : State) (a : Nat) (sg : Signature) : Prop where
  rip : s.rip = BitVec.ofNat 64 (bias + a)
  /-- The return address is on top of the aligned stack. -/
  low : (s₀.regs rsp).toNat - depth ≤ (s.regs rsp).toNat
  high : (s.regs rsp).toNat ≤ (s₀.regs rsp).toNat
  aligned : (s.regs rsp).toNat % 16 = 8
  /-- The number of vector registers for a variadic function. -/
  vector : sg.sig_cc.cc_vararg.isSome = true → (Calls.low (s.regs 0)).toNat ≤ 8
  ready : D.ready s.mem

/-- Memory in use by the program: variables and the active stack frames. -/
def Visible (L : Parts) (bias : Nat) (s₀ s : State) (a : Nat) : Prop :=
  (s.regs rsp).toNat + 8 ≤ a ∧ a < (s₀.regs rsp).toNat ∨ L.Owned bias a

/-- What the program relies on after each call. The free stack may be used. -/
structure Answered (D : Domain) (depth : Nat) (s₀ s t : State) (v : Val) : Prop where
  value : Shows v (t.regs 0)
  rip : t.rip = BitVec.ofNat 64 (read s.mem (s.regs rsp).toNat 8)
  sp : t.regs rsp = s.regs rsp + 8
  kept : ∀ r ∈ callee, t.regs r = s.regs r
  memory : ∀ a, a < (s₀.regs rsp).toNat - depth ∨ (s.regs rsp).toNat ≤ a → ¬ D.owns a → t.mem a = s.mem a
  ready : D.ready t.mem

/-- External functions obey the calling convention and have the given
    meaning, from every state that the program may call them in. -/
def Obeys (F : Meaning) (L : Parts) (D : Domain) (bias depth : Nat) (s₀ : State)
    (call : State → State × Trace) : Prop :=
  ∀ a name sg rs, L.gate a name sg → places sg = some rs → ∀ s, Granted D bias depth s₀ s a sg →
    ∀ vs m v tr, Val.has_type_list vs (proj_sig_args sg) → Seen (Visible L bias s₀ s) s.mem vs (rs.map fun r => s.regs (num r)) m →
      F name sg vs m = some (v,tr) → Answered D depth s₀ s (call s).1 v ∧ (call s).2 = tr

/-- Loaded addresses of the external functions. -/
def Parts.Gate (L : Parts) (bias : Nat) (w : Word) : Prop :=
  ∃ a name sg, L.gate a name sg ∧ w = BitVec.ofNat 64 (bias + a)

/-- For every caller, every choice of undefined flags and all external
    functions with the given meaning, the bytes run to the caller's return
    address along the same link-time addresses and with the same events. -/
def Answers (F : Meaning) (L : Parts) (depth : Nat) (pcs : List Nat) (tr : Trace) (n : Int32) : Prop :=
  ∀ bias s, Caller L bias depth s → ∀ D : Domain, D.Fits L bias depth s → ∀ choices : Nat → Choice,
    (∀ i, Obeys F L D bias depth s (choices i).call) → ∃ t,
      Exec (L.Gate bias) (Popped s) choices s (loaded bias pcs) tr t ∧
        Returned (fun a => L.Owned bias a ∨ D.owns a) n depth s t

/-- No other addresses, events, final state or result are possible. -/
theorem Answers.unique {F L depth pcs tr n} (h : Answers F L depth pcs tr n) {bias s} (caller : Caller L bias depth s)
    {D : Domain} (fits : D.Fits L bias depth s) {choices : Nat → Choice}
    (obeys : ∀ i, Obeys F L D bias depth s (choices i).call) {ws tr' t}
    (hr : Exec (L.Gate bias) (Popped s) choices s ws tr' t) :
    ws = loaded bias pcs ∧ tr' = tr ∧ Returned (fun a => L.Owned bias a ∨ D.owns a) n depth s t := by
  obtain ⟨t',ht,hret⟩ := h bias s caller D fits choices obeys
  obtain ⟨rfl,rfl,rfl⟩ := hr.unique ht
  exact ⟨rfl,rfl,hret⟩

/-! ## A call seen from both sides -/

theorem Rel.shows {w : World} {v x} (h : Rel w v x) : Shows v x := by
  cases v with
  | Vptr => trivial
  | _ => exact h

theorem Shows.clean {w : World} {v x} (h : Shows v x) (hn : Open.number v = true) : Clean w v x := by
  cases v with
  | Vundef => exact ⟨trivial,trivial⟩
  | Vint => exact ⟨trivial,h⟩
  | Vlong => exact ⟨trivial,h⟩
  | _ => exact nomatch hn

section Call
variable {E : Env} {ge : genv}

/-- The address of a visible byte. -/
theorem Entered.byte (good : E.Good ge) (full : E.w.full = true) {rs m s e cs n result}
    (h : Entered E rs m s e cs n result) {b : LCC.Block} {o i : Word} {x : Word} {c : Byte} (hr : Rel E.w (.Vptr b o) x)
    (hb : Mem.loadbytes (forget E.w.stk (Open.hidden (POfs.unsigned (ofs (e : Int)))) m) b
      (POfs.unsigned (POfs.add o i)) 1 = some [.Byte c]) :
    ((E.w.top - e + 8 ≤ (x + i).toNat ∧ (x + i).toNat < E.w.top) ∨
      ∃ a n, E.w.place b = some (a,n) ∧ a ≤ (x + i).toNat ∧ (x + i).toNat < a + n) ∧
      s.mem (x + i).toNat = c.toNat := by
  obtain ⟨hp,hc,hl⟩ := forget_byte hb
  have := good.fits.room
  have := good.fits.limit
  have := good.fits.high
  have hlow := h.low
  have h0 := outer_eq
  have h1 : stackSize = 8388608 := rfl
  have hu : POfs.unsigned (POfs.add o i) = ((o + i).toNat : Int) := rfl
  by_cases hs : b = E.w.stk
  · subst hs
    have hl := hl rfl
    unfold Open.hidden at hl
    have hl := of_decide_eq_false hl
    rw [ofs_unsigned (by omega) (by omega)] at hl
    generalize hq : POfs.unsigned (POfs.add o i) = q at *
    have hx : x + i = BitVec.ofInt 64 (E.w.top - (outer - q)) := by
      rw [Rel.stack.mp hr, ← slot_ofs]
      unfold World.slot
      rw [show ofs (outer - q) = o + i from ?_, BitVec.add_assoc]
      unfold ofs
      rw [show outer - (outer - q) = (((o + i).toNat : Nat) : Int) by omega, BitVec.ofInt_natCast,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hn : (x + i).toNat = (E.w.top - (outer - q)).toNat := by
      rw [hx]
      exact word_toNat (by omega) (by omega)
    refine ⟨.inl (by omega),?_⟩
    have := h.mem.cells E.w.stk q (x + i).toNat (by
      unfold World.addr
      rw [if_pos rfl, if_pos (by omega), hn]
      congr 1
      omega)
    unfold cell at this
    rw [hc] at this
    exact this
  · cases hpl : E.w.place b with
    | none =>
      have := h.data.rest full b hpl hs _ _ _ hp
      exact nomatch this
    | some y =>
      obtain ⟨a,n⟩ := y
      obtain ⟨lo,hi⟩ := h.data.bounded _ _ _ hpl _ _ _ hp
      have range := good.fits.range _ _ _ hpl
      have hx : x + i = BitVec.ofNat 64 a + (o + i) := by
        rw [hr (BitVec.ofNat 64 a) (by unfold World.origin; rw [if_neg hs, hpl]; rfl), BitVec.add_assoc]
      have hn : (x + i).toNat = a + (o + i).toNat := by
        rw [hx, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a) (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨.inr ⟨a,n,rfl,by omega,by omega⟩,?_⟩
      have := (h.data.clean _ _ _ hpl (o + i).toNat (by omega)).cell
      unfold cell at this
      rw [← hu, hc, ← hn] at this
      exact this

theorem Entered.seen (good : E.Good ge) (full : E.w.full = true) {rs m s e cs n result}
    (h : Entered E rs m s e cs n result) (regs : List Ireg) {visible : Nat → Prop}
    (hv : ∀ x, (E.w.top - e + 8 ≤ x ∧ x < E.w.top) ∨ (∃ b a n, E.w.place b = some (a,n) ∧ a ≤ x ∧ x < a + n) →
      visible x) :
    Seen visible s.mem (regs.map fun r => rs (.IR r)) (regs.map fun r => s.regs (num r))
      (forget E.w.stk (Open.hidden (POfs.unsigned (ofs (e : Int)))) m) := by
  refine ⟨by rw [List.length_map, List.length_map],fun x hx => ?_,fun b o w hx i c hb => ?_⟩
  · rw [List.zip_map'] at hx
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
    exact (h.regs r).shows
  · rw [List.zip_map'] at hx
    obtain ⟨r,_,he⟩ := List.mem_map.mp hx
    injection he with h1 h2
    have hr := h.regs r
    rw [h1, h2] at hr
    obtain ⟨hs,hm⟩ := h.byte good full hr hb
    exact ⟨hv _ (hs.imp_right fun ⟨a,n,h⟩ => ⟨b,a,n,h⟩),hm⟩

theorem Entered.rsp_eq (good : E.Good ge) {rs m s e cs n result} (h : Entered E rs m s e cs n result) :
    s.regs rsp = BitVec.ofInt 64 ((E.w.top : Int) - (e : Int)) ∧ (s.regs rsp).toNat = E.w.top - e := by
  have hr : s.regs rsp = BitVec.ofInt 64 ((E.w.top : Int) - (e : Int)) := by
    have := h.regs .RSP
    rw [h.sp, Rel.stack, slot_ofs] at this
    exact this
  exact ⟨hr,by rw [hr]; exact position_toNat good.fits h.low⟩

end Call

/-- The same program and caller after another memory outside of it. -/
def Env.renew (E : Env) (mm : Machine.Mem) : Env := { E with entry := { E.entry with mem := mm } }

theorem Frame.renew {E : Env} {m mm A e cs} (h : Frame E m mm A e cs) (mm' : Machine.Mem) :
    Frame (E.renew mm') m mm A e cs := ⟨h.saved,h.value,h.slot,h.spill⟩

theorem Stack.renew {E : Env} {m mm e cs args result} (h : Stack E m mm e cs args result) (mm' : Machine.Mem) :
    Stack (E.renew mm') m mm e cs args result := by
  induction h with
  | base hs => exact .base (E := E.renew mm') hs
  | call t l a b asm ret fr k room _ ih =>
    exact .call (E := E.renew mm') t l a ⟨b.link,b.plain,b.clean⟩ asm ret (fr.renew mm') k room ih

theorem Stack.eight {E : Env} {m mm e cs args result} (h : Stack E m mm e cs args result) : 8 ≤ e ∨ e = 0 := by
  cases h with
  | base => exact .inr rfl
  | call => exact .inl (Nat.le_add_left _ _)

/-- Another memory outside of the program and its stack. -/
theorem Env.Good.renew {E : Env} {ge : genv} (good : E.Good ge) {mm : Machine.Mem}
    (h : ∀ a, a < E.w.top - E.w.depth ∨ E.w.top ≤ a → (∃ f ∈ E.table, ∃ x ∈ f.texts, E.bias + x.1 ≤ a ∧
      a < E.bias + x.1 + x.2.length) → mm a = E.entry.mem a) : (E.renew mm).Good ge := by
  refine ⟨good.fits,good.sound,good.found,good.distinct,good.foreign,good.entry,good.still,good.known,good.joined,
    fun f hf x hx => ?_,good.range,good.apart,good.constant,good.imports⟩
  have hl := good.loaded f hf x hx
  unfold Machine.Holds at hl ⊢
  refine Eq.trans ?_ hl
  apply List.map_congr_left
  intro a ha
  have := List.mem_range.mp ha
  have := good.apart f hf x hx
  change mm (E.bias + x.1 + a) = E.entry.mem (E.bias + x.1 + a)
  exact h _ (by omega) ⟨f,hf,x,hx,by omega,by omega⟩

private theorem saved_same {rs : regset} {r : Ireg} (h : num r ∈ callee) :
    undef_caller_save_regs rs (.IR r) = rs (.IR r) := by
  cases r <;> first | exact absurd h (by decide) | rfl

private theorem others_lost {rs : regset} {r : Ireg} (h : num r ∉ callee) (hs : r ≠ .RSP) :
    undef_caller_save_regs rs (.IR r) = .Vundef := by
  cases r <;> first | exact absurd (by decide) h | exact absurd rfl hs | rfl

private theorem flags_lost {rs : regset} (c : crbit) : undef_caller_save_regs rs (.CR c) = .Vundef := by
  cases c <;> rfl

private theorem floats_lost {rs : regset} (r : Freg) : undef_caller_save_regs rs (.FR r) = .Vundef := by
  cases r <;> rfl

/-- The function has returned to an active function or to the caller. -/
theorem Entered.answered {E : Env} {ge : genv} (good : E.Good ge) {rs m s e cs v ra t}
    (h : Entered E rs m s e cs 0 true) (top : Mem.loadv Mptr m (.Vptr E.w.stk (ofs (e : Int))) = some ra)
    (value : Shows v (t.regs 0)) (number : Open.number v = true)
    (rip : t.rip = BitVec.ofNat 64 (read s.mem (s.regs rsp).toNat 8))
    (sp : t.regs rsp = s.regs rsp + 8) (kept : ∀ r ∈ callee, t.regs r = s.regs r)
    (region : ∀ a, E.w.top - e ≤ a → a < E.w.top + 8 → t.mem a = s.mem a)
    (data : ∀ b a n x, E.w.place b = some (a,n) → a ≤ x → x < a + n → t.mem x = s.mem x)
    (code : ∀ a, a < E.w.top - E.w.depth ∨ E.w.top ≤ a → (∃ f ∈ E.table, ∃ x ∈ f.texts, E.bias + x.1 ≤ a ∧
      a < E.bias + x.1 + x.2.length) → t.mem a = s.mem a) :
    (E.renew t.mem).Good ge ∧ Arrives (E.renew t.mem) (Open.resumed v ra E.w.stk (ofs (e : Int)) rs m) t := by
  have fits := good.fits
  have room := fits.room
  have limit := fits.limit
  have hlow := h.low
  have h0 := outer_eq
  obtain ⟨hreg,hnat⟩ := h.rsp_eq good
  have hu : POfs.unsigned (ofs (e : Int)) = outer - e := ofs_unsigned (by omega) (by omega)
  -- Contents known to the program are kept.
  have cells : ∀ b o, b ≠ E.w.stk ∨ outer - e ≤ o →
      cell (forget E.w.stk (fun i => decide (i < POfs.unsigned (ofs (e : Int)))) m) b o = cell m b o := by
    intro b o ho
    unfold cell
    rw [forget_get, if_neg]
    rintro ⟨hb,hl⟩
    have := of_decide_eq_true hl
    rcases ho with ho | ho
    · exact ho hb
    · omega
  have above : Above E m (forget E.w.stk (fun i => decide (i < POfs.unsigned (ofs (e : Int)))) m) s.mem t.mem e := by
    refine ⟨fun ch j v hj h8 hs hl => ?_,fun a h1 h2 => region a h1 (by omega),fun o h1 _ => cells _ o (.inr h1)⟩
    refine forget_loadv hl fun i h1 _ _ => decide_eq_false ?_
    rw [ofs_unsigned (by omega) (by omega)] at h1
    omega
  have hmem : MemRel E.w (forget E.w.stk (fun i => decide (i < POfs.unsigned (ofs (e : Int)))) m) t.mem := by
    refine ⟨fun b o p hp => ?_,fun o ho => ?_⟩
    · by_cases hb : b = E.w.stk
      · subst hb
        by_cases hl : o < outer - e
        · have : cell (forget E.w.stk (fun i => decide (i < POfs.unsigned (ofs (e : Int)))) m) E.w.stk o = .Undef := by
            unfold cell
            rw [forget_get, if_pos ⟨rfl,decide_eq_true (by omega)⟩]
          rw [this]
          trivial
        · rw [cells _ o (.inr (by omega))]
          have hc := h.mem.cells _ _ _ hp
          unfold World.addr at hp
          rw [if_pos rfl] at hp
          by_cases hin : outer - E.w.depth ≤ o ∧ o < outer
          · rw [if_pos hin] at hp
            cases hp
            rw [region _ (by omega) (by omega)]
            exact hc
          · rw [if_neg hin] at hp
            cases hp
      · rw [cells _ o (.inl hb)]
        have hc := h.mem.cells _ _ _ hp
        unfold World.addr at hp
        rw [if_neg hb] at hp
        obtain ⟨a,n,hpl,_,_,rfl⟩ := World.data_some hp
        rw [data _ _ _ _ hpl (by omega) (by omega)]
        exact hc
    · unfold cell
      rw [forget_get, if_pos ⟨rfl,decide_eq_true (by omega)⟩]
  have hdata : Data E.w (forget E.w.stk (fun i => decide (i < POfs.unsigned (ofs (e : Int)))) m) t.mem := by
    refine ⟨h.data.bounded,fun b a n hpl i hi => ?_,h.data.inert,h.data.rest,h.data.frozen⟩
    have hb : b ≠ E.w.stk := by
      intro e
      rw [e, fits.own] at hpl
      exact nomatch hpl
    rw [cells _ _ (.inl hb), data _ _ _ _ hpl (by omega) (by omega)]
    exact h.data.clean _ _ _ hpl i hi
  have good' := good.renew (mm := t.mem) fun a h1 h2 => (code a h1 h2).trans (by
    obtain ⟨f,hf,y,hy,_⟩ := h2
    refine h.outside a h1 fun b x n hp => ?_
    have := good.constant f hf y hy b x n hp
    omega)
  refine ⟨good',?_⟩
  have stack := (h.stack.above good above hlow).renew t.mem
  have hw : s.regs rsp + 8 = BitVec.ofInt 64 ((E.w.top : Int) - ((e : Int) - 8)) := by
    rw [hreg]
    change BitVec.ofInt 64 _ + BitVec.ofInt 64 8 = _
    rw [← BitVec.ofInt_add]
    exact congrArg (BitVec.ofInt 64) (by omega)
  have hup : POfs.add (ofs (e : Int)) (POfs.repr 8) = ofs ((e : Int) - 8) := ofs_add _ _
  unfold Open.resumed
  rw [hup]
  have keep : ∀ {r : Ireg}, num r ∈ callee → Pregmap.set .PC ra (Pregmap.set (.IR .RSP) (.Vptr E.w.stk (ofs ((e : Int) - 8)))
      (Pregmap.set (.IR .RAX) v (undef_caller_save_regs rs))) (.IR r) = rs (.IR r) := by
    intro r hr
    have h1 : r ≠ .RSP := fun e => callee_rsp hr (e ▸ rfl)
    have h2 : r ≠ .RAX := fun e => absurd (e ▸ hr) (by decide)
    simp only [Pregmap.set, reduceCtorEq, Preg.IR.injEq, h1, h2, if_false]
    exact saved_same hr
  refine stack.resume good' (ra := ra) ?_ (if_pos rfl) rfl ?_ (sp.trans hw) ?_ ?_ ?_ rfl hmem h.bounded hdata
    (fun _ _ _ => rfl) hlow ⟨fun r hr => (kept r hr).trans (h.kept.1 r hr),fun r hr => (keep hr).trans (h.kept.2 r hr)⟩
    fun _ => value.clean number
  · rcases h.stack.eight with h8 | rfl
    · exact above.asm _ _ _ (Nat.le_refl _) (.inl h8) (Int.le_of_eq mptr_size) top
    · exact above.asm _ _ _ (Nat.le_refl _) (.inr rfl) (Int.le_of_eq mptr_size) top
  · rw [rip, hnat]
    exact congrArg (BitVec.ofNat 64) (read_congr fun i hi => region _ (by omega) (by omega)).symm
  · intro r
    by_cases hr : num r ∈ callee
    · rw [keep hr, kept _ hr]
      exact h.regs r
    · by_cases h1 : r = .RSP
      · subst h1
        refine Rel.stack.mpr ?_
        rw [slot_ofs]
        exact sp.trans hw
      · by_cases h2 : r = .RAX
        · subst h2
          exact (value.clean number).rel
        · simp only [Pregmap.set, reduceCtorEq, Preg.IR.injEq, h1, h2, if_false]
          rw [others_lost hr h1]
          trivial
  · intro c n hc
    simp only [Pregmap.set, reduceCtorEq, if_false] at hc
    rw [flags_lost] at hc
    exact nomatch hc
  · intro r
    simp only [Pregmap.set, reduceCtorEq, if_false]
    rw [floats_lost]
    trivial

end LCC.Binary.Calls
