/- Machine execution with external functions, which are reached at fixed
   addresses and act in one step, and what they are trusted for. The
   contract speaks about machine states. The meaning which the expanded Asm
   gives to a function enters only through the bytes that both can see. -/
import LCC.X86.Binary.Calls.Caller
import LCC.X86.Binary.Calls.Effect
import LCC.X86.AsmexpandProof.External

namespace LCC.Binary.Calls

open Asm AsmexpandProof
open AsmexpandProof.Open (Meaning Place places outcome)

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

/-- An address in one of these regions, each with an address and a size.
    They are the blocks which `malloc` has made and which are still in use. -/
def Held (H : List (Nat × Nat)) (a : Nat) : Prop := ∃ x ∈ H, x.1 ≤ a ∧ a < x.1 + x.2

/-- Memory which belongs to the external functions, and what has to hold
    there for them to work, such as the contents of the linkage table and of
    the lists of `malloc`. The contents of blocks in use belong to the program. -/
structure Domain where
  owns : Nat → Prop
  ready : List (Nat × Nat) → Machine.Mem → Prop
  only : ∀ H mm mm', (∀ a, owns a → ¬ Held H a → mm' a = mm a) → ready H mm → ready H mm'

/-- The domain is apart from the program, the stack region and the caller's
    return address. The stack pointer is aligned as the ABI requires. -/
structure Domain.Fits (D : Domain) (L : Parts) (bias depth : Nat) (s : State) : Prop where
  ready : D.ready [] s.mem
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

/-- The word at the place of an argument. One on the stack takes eight bytes,
    and the upper half does not count for 32-bit types. -/
def _root_.LCC.AsmexpandProof.Open.Place.word (s : State) : Place → Word
  | .int r => s.regs (num r)
  | .float r => s.xmm (fnum r)
  | .stack k _ => BitVec.ofNat 64 (read s.mem ((s.regs rsp).toNat + 8 + k) 8)

/-- The result: XMM0 for floating-point types, else RAX. -/
def result (sg : Signature) (t : State) : Word :=
  if outcome sg = .FR .XMM0 then t.xmm 0 else t.regs 0

/-- An abstract view of argument words and of visible memory: numbers agree,
    and every defined byte at a constant distance from a pointer argument is
    visible and agrees. -/
structure Seen (visible : Nat → Prop) (mm : Machine.Mem) (vs : List Val) (ws : List Word) (m : LCC.Mem) : Prop where
  length : vs.length = ws.length
  numbers : ∀ x ∈ vs.zip ws, Shows x.1 x.2
  bytes : ∀ b o w, (Val.Vptr b o,w) ∈ vs.zip ws → ∀ (i : Word) c,
    Mem.loadbytes m b (POfs.unsigned (POfs.add o i)) 1 = some [.Byte c] →
      visible (w + i).toNat ∧ mm (w + i).toNat = c.toNat

/-- What the program grants at each call. `s₀` is the state at its start, and
    H are the blocks in use. -/
structure Granted (D : Domain) (bias depth : Nat) (s₀ : State) (H : List (Nat × Nat)) (s : State) (a : Nat)
    (sg : Signature) : Prop where
  rip : s.rip = BitVec.ofNat 64 (bias + a)
  /-- The return address is on top of the aligned stack. -/
  low : (s₀.regs rsp).toNat - depth ≤ (s.regs rsp).toNat
  high : (s.regs rsp).toNat ≤ (s₀.regs rsp).toNat
  aligned : (s.regs rsp).toNat % 16 = 8
  /-- The number of vector registers for a variadic function. -/
  vector : sg.sig_cc.cc_vararg.isSome = true → (Calls.low (s.regs 0)).toNat ≤ 8
  ready : D.ready H s.mem

/-- Memory in use by the program: variables, the active stack frames and the
    blocks from `malloc`. -/
def Visible (L : Parts) (bias : Nat) (s₀ : State) (H : List (Nat × Nat)) (s : State) (a : Nat) : Prop :=
  (s.regs rsp).toNat + 8 ≤ a ∧ a < (s₀.regs rsp).toNat ∨ L.Owned bias a ∨ Held H a

/-- What the program relies on after each call, where H are the blocks still
    in use. The free stack may be used. -/
structure Back (D : Domain) (depth : Nat) (s₀ : State) (H : List (Nat × Nat)) (s t : State) : Prop where
  rip : t.rip = BitVec.ofNat 64 (read s.mem (s.regs rsp).toNat 8)
  sp : t.regs rsp = s.regs rsp + 8
  kept : ∀ r ∈ callee, t.regs r = s.regs r
  memory : ∀ a, a < (s₀.regs rsp).toNat - depth ∨ (s.regs rsp).toNat ≤ a → ¬ D.owns a ∨ Held H a → t.mem a = s.mem a

/-- After the call of a function with a result. -/
structure Answered (D : Domain) (depth : Nat) (s₀ : State) (H : List (Nat × Nat)) (s t : State) (sg : Signature)
    (v : Val) : Prop where
  back : Back D depth s₀ H s t
  value : Shows v (result sg t)
  ready : D.ready H t.mem

/-- A region for a new block: it belongs to the external functions and is not
    in use. Also a block without bytes has an address of its own. -/
structure Region (D : Domain) (H : List (Nat × Nat)) (a n : Nat) : Prop where
  positive : 0 < a
  high : a + n < 2^64
  start : D.owns a
  inside : ∀ x, a ≤ x → x < a + n → D.owns x ∧ ¬ Held H x
  new : ∀ x ∈ H, x.1 ≠ a

/-- After the call of a function which writes these pieces: the program sees
    their bytes, and nothing else has changed. -/
structure Changed (D : Domain) (depth : Nat) (s₀ : State) (H : List (Nat × Nat)) (s t : State) (sg : Signature)
    (ws : List Word) (writes : Writes) (r : LCC.Cparser.CSemantics.Objects.Result) : Prop where
  back : Back D depth s₀ H { s with mem := pour ws writes s.mem } t
  value : Returns ws r (result sg t)
  ready : D.ready H t.mem

/-- After a call of `malloc`: RAX is null, or the address of a new block. -/
structure Provided (D : Domain) (depth : Nat) (s₀ : State) (H : List (Nat × Nat)) (s t : State) : Prop where
  back : Back D depth s₀ H s t
  block : t.regs 0 = 0 ∧ D.ready H t.mem ∨
    Region D H (t.regs 0).toNat (s.regs 7).toNat ∧ D.ready (((t.regs 0).toNat,(s.regs 7).toNat) :: H) t.mem

/-- After a call of `free` with these blocks left. -/
structure Released (D : Domain) (depth : Nat) (s₀ : State) (H : List (Nat × Nat)) (s t : State) : Prop where
  back : Back D depth s₀ H s t
  ready : D.ready H t.mem

/-- The names of the functions which change the blocks in use. -/
def managing (name : String) : Bool := name = "malloc" || name = "free"

/-- External functions obey the calling convention and have the given
    meaning, from every state that the program may call them in. `malloc`
    and `free` have the meaning of CompCert, but `malloc` may fail. -/
structure Obeys (F : Service) (L : Parts) (D : Domain) (bias depth : Nat) (s₀ : State)
    (call : State → State × Trace) : Prop where
  answers : ∀ f, F = .reads f → ∀ a name sg ps, L.gate a name sg → managing name = false → places sg = some ps →
    ∀ H s, Granted D bias depth s₀ H s a sg →
    ∀ vs m v tr, Val.has_type_list vs (proj_sig_args sg) → Seen (Visible L bias s₀ H s) s.mem vs (ps.map (·.word s)) m →
      f name sg vs m = some (v,tr) → Answered D depth s₀ H s (call s).1 sg v ∧ (call s).2 = tr
  /-- A function which writes does so in memory in use by the program. -/
  changes : ∀ W, F = .writes W → ∀ a name sg ps, L.gate a name sg → managing name = false → places sg = some ps →
    ∀ H s, Granted D bias depth s₀ H s a sg →
    ∀ vs m as e X v, Val.has_type_list vs (proj_sig_args sg) →
      Seen (Visible L bias s₀ H s) s.mem vs (ps.map (·.word s)) m →
      vs.mapM LCC.Cparser.CSemantics.Objects.Arg.of = some as → (W name sg as).run vs m = some (e,X) →
      e.value.get vs sg.sig_res = some v → Covered (Visible L bias s₀ H s) (ps.map (·.word s)) e.writes →
        Changed D depth s₀ H s (call s).1 sg (ps.map (·.word s)) e.writes e.value ∧
          (call s).2 = LCC.Cparser.CSemantics.Objects.events e.log
  malloc : ∀ a sg, L.gate a "malloc" sg → ∀ H s, Granted D bias depth s₀ H s a (ef_sig .EF_malloc) →
    Provided D depth s₀ H s (call s).1 ∧ (call s).2 = E0
  free : ∀ a sg, L.gate a "free" sg → ∀ H s, Granted D bias depth s₀ H s a (ef_sig .EF_free) →
    (s.regs 7 = 0 → Released D depth s₀ H s (call s).1 ∧ (call s).2 = E0) ∧
    ∀ x ∈ H, (s.regs 7).toNat = x.1 → Released D depth s₀ (H.filter (·.1 ≠ x.1)) s (call s).1 ∧ (call s).2 = E0

/-- Loaded addresses of the external functions. -/
def Parts.Gate (L : Parts) (bias : Nat) (w : Word) : Prop :=
  ∃ a name sg, L.gate a name sg ∧ w = BitVec.ofNat 64 (bias + a)

/-- On the way along these addresses and with these events, a call of
    `malloc` returned a null pointer. CompCert's `malloc` never does, so
    nothing is known about the program from there. -/
def Starved (L : Parts) (bias : Nat) (stop : State → Prop) (choices : Nat → Choice) (s : State) (ws : List Word)
    (tr : Trace) : Prop :=
  ∃ xs ys t₁ t₂ s', ws = xs ++ ys ∧ tr = t₁ ** t₂ ∧ Moves (L.Gate bias) stop choices s xs t₁ s' ∧ ¬ stop s' ∧
    (∃ a sg, L.gate a "malloc" sg ∧ s'.rip = BitVec.ofNat 64 (bias + a)) ∧ ((choices xs.length).call s').1.regs 0 = 0

theorem Starved.append {L : Parts} {bias stop choices s xs tr t ys tr'} (a : Moves (L.Gate bias) stop choices s xs tr t)
    (b : Starved L bias stop (fun i => choices (i + xs.length)) t ys tr') :
    Starved L bias stop choices s (xs ++ ys) (tr ** tr') := by
  obtain ⟨us,vs,t₁,t₂,s',rfl,rfl,hm,go,hg,hz⟩ := b
  refine ⟨xs ++ us,vs,tr ** t₁,t₂,s',(List.append_assoc ..).symm,(Eapp_assoc ..).symm,a.append hm,go,hg,?_⟩
  rwa [List.length_append, Nat.add_comm xs.length]

/-- For every caller, every choice of undefined flags and all external
    functions with the given meaning, the bytes run to the caller's return
    address along the same link-time addresses and with the same events,
    unless a call of `malloc` fails before that. -/
def Answers (F : Service) (L : Parts) (depth : Nat) (pcs : List Nat) (tr : Trace) (n : Int32) : Prop :=
  ∀ bias s, Caller L bias depth s → ∀ D : Domain, D.Fits L bias depth s → ∀ choices : Nat → Choice,
    (∀ i, Obeys F L D bias depth s (choices i).call) → (∃ t,
      Exec (L.Gate bias) (Popped s) choices s (loaded bias pcs) tr t ∧
        Returned (fun a => L.Owned bias a ∨ D.owns a) n depth s t) ∨
      Starved L bias (Popped s) choices s (loaded bias pcs) tr

/-- A program which does not call `malloc` always returns. -/
theorem Answers.always {F L depth pcs tr n} (h : Answers F L depth pcs tr n) (plain : ∀ a sg, ¬ L.gate a "malloc" sg)
    {bias s} (caller : Caller L bias depth s) {D : Domain} (fits : D.Fits L bias depth s) {choices : Nat → Choice}
    (obeys : ∀ i, Obeys F L D bias depth s (choices i).call) : ∃ t,
      Exec (L.Gate bias) (Popped s) choices s (loaded bias pcs) tr t ∧
        Returned (fun a => L.Owned bias a ∨ D.owns a) n depth s t :=
  (h bias s caller D fits choices obeys).resolve_right fun ⟨_,_,_,_,_,_,_,_,_,⟨a,sg,hg,_⟩,_⟩ => plain a sg hg

/-- No other addresses, events, final state or result are possible. -/
theorem Answers.unique {F L depth pcs tr n} (h : Answers F L depth pcs tr n) {bias s} (caller : Caller L bias depth s)
    {D : Domain} (fits : D.Fits L bias depth s) {choices : Nat → Choice}
    (obeys : ∀ i, Obeys F L D bias depth s (choices i).call) {ws tr' t}
    (hr : Exec (L.Gate bias) (Popped s) choices s ws tr' t) :
    ws = loaded bias pcs ∧ tr' = tr ∧ Returned (fun a => L.Owned bias a ∨ D.owns a) n depth s t ∨
      Starved L bias (Popped s) choices s (loaded bias pcs) tr := by
  refine (h bias s caller D fits choices obeys).imp_left ?_
  rintro ⟨t',ht,hret⟩
  obtain ⟨rfl,rfl,rfl⟩ := hr.unique ht
  exact ⟨rfl,rfl,hret⟩

/-! ## A call seen from both sides -/

theorem Rel.shows {w : World} {v x} (h : Rel w v x) : Shows v x := by
  cases v with
  | Vptr => trivial
  | _ => exact h

theorem Shows.clean {w : World} {v x} (h : Shows v x) (hn : Open.number v = true) : Clean w v x := by
  cases v with
  | Vptr => exact nomatch hn
  | _ => exact ⟨trivial,h⟩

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
      omega) fun hb => (hb rfl).elim
    unfold cell at this
    rw [hc] at this
    exact this
  · cases hpl : E.w.place b with
    | none =>
      have := h.data.rest full b hpl hs _ _ _ hp
      exact nomatch this
    | some y =>
      obtain ⟨a,n⟩ := y
      have hi := h.data.bounded _ _ _ hpl _ _ _ hp
      have range := good.fits.range _ _ _ hpl
      have hx : x + i = BitVec.ofNat 64 a + (o + i) := by
        rw [hr (BitVec.ofNat 64 a) (by unfold World.origin; rw [if_neg hs, hpl]; rfl), BitVec.add_assoc]
      have hn : (x + i).toNat = a + (o + i).toNat := by
        rw [hx, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a) (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨.inr ⟨a,n,rfl,by omega,by omega⟩,?_⟩
      have := (h.data.clean _ _ _ hpl (o + i).toNat (by
        rw [← hu]
        exact Mem.perm_implies _ _ _ _ _ _ hp (.perm_any_N _))).cell
      unfold cell at this
      rw [← hu, hc, ← hn] at this
      exact this

theorem Entered.rsp_eq (good : E.Good ge) {rs m s e cs n result} (h : Entered E rs m s e cs n result) :
    s.regs rsp = BitVec.ofInt 64 ((E.w.top : Int) - (e : Int)) ∧ (s.regs rsp).toNat = E.w.top - e := by
  have hr : s.regs rsp = BitVec.ofInt 64 ((E.w.top : Int) - (e : Int)) := by
    have := h.regs .RSP
    rw [h.sp, Rel.stack, slot_ofs] at this
    exact this
  exact ⟨hr,by rw [hr]; exact position_toNat good.fits h.low⟩

theorem loadv_type {ch m b o v} (h : Mem.loadv ch m (.Vptr b o) = some v) : Val.has_type v (type_of_chunk ch) := by
  rw [(loadv_inv h).2]
  exact decode_val_type ..

/-- Every argument is the word at its place. -/
theorem Entered.place (good : E.Good ge) {rs m s e cs n result} (h : Entered E rs m s e cs n result)
    {q : Place} {v : Val} (hv : q.read rs m E.w.stk (ofs (e : Int)) = some v)
    (ht : ∀ k t, q = .stack k t → t = .Tint ∨ t = .Tlong ∨ t = .Tfloat ∨ t = .Tsingle) :
    Rel E.w v (q.word s) := by
  cases q with
  | int r => cases hv; exact h.regs r
  | float r => cases hv; exact h.floats r
  | stack k t =>
    change (if _ then Mem.loadv _ m _ else none) = some v at hv
    split at hv
    · next hle =>
      have := good.fits.room
      have := good.fits.limit
      have := good.fits.high
      have hlow := h.low
      have h0 := outer_eq
      have h1 : stackSize = 8388608 := rfl
      have hnat := (h.rsp_eq good).2
      have ht := ht k t rfl
      have hc : Chunk (chunk_of_type t) := by
        rcases ht with rfl | rfl | rfl | rfl <;> simp [Chunk, chunk_of_type]
      have hw := hc.width
      rw [hc.chunk, ofs_unsigned (by omega) (by omega)] at hle
      rw [show POfs.add (ofs (e : Int)) (POfs.repr (8 + (k : Int))) = ofs ((e : Int) - (8 + (k : Int))) from
        ofs_add _ _] at hv
      have hr := h.mem.stack_load good.fits h.bounded hc (by omega) (by omega) hv
      have hp : (BitVec.ofInt 64 (E.w.top - ((e : Int) - (8 + (k : Int))))).toNat = (s.regs rsp).toNat + 8 + k := by
        rw [hnat, word_toNat (by omega) (by omega)]
        omega
      rw [hp] at hr
      have small : ∀ {p : Nat}, Calls.low (BitVec.setWidth 64 (BitVec.ofNat 32 (read s.mem p 4))) =
          Calls.low (BitVec.ofNat 64 (read s.mem p 8)) := by
        intro p
        rw [low_read]
        exact BitVec.setWidth_setWidth_of_le _ (by decide)
      have hty := loadv_type hv
      change Rel E.w v (BitVec.ofNat 64 (read s.mem ((s.regs rsp).toNat + 8 + k) 8))
      rcases ht with rfl | rfl | rfl | rfl
      · cases v with
        | Vundef => trivial
        | Vint n => exact small.symm.trans hr
        | Vptr => exact nomatch hty
        | _ => exact hty.elim
      · exact hr
      · exact hr
      · cases v with
        | Vundef => trivial
        | Vsingle n => exact small.symm.trans hr
        | _ => exact hty.elim
    · cases hv

theorem places_plain {sg : Signature} {ps : List Place} (h : places sg = some ps) :
    ∀ k t, Place.stack k t ∈ ps → t = .Tint ∨ t = .Tlong ∨ t = .Tfloat ∨ t = .Tsingle := by
  unfold places at h
  generalize loc_arguments sg = ls at h
  induction ls generalizing ps with
  | nil => cases h; exact fun _ _ h => nomatch h
  | cons l ls ih =>
    rw [List.mapM_cons] at h
    obtain ⟨q,hq,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨qs,hqs,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    intro k t hm
    rcases List.mem_cons.mp hm with rfl | hm
    · split at hq
      · split at hq <;> cases hq
      · split at hq
        · next hp => cases hq; exact hp.2
        · cases hq
      · cases hq
    · exact ih hqs k t hm

/-- All arguments in order, each with its word. -/
theorem Entered.arguments (good : E.Good ge) {rs m s e cs n result} (h : Entered E rs m s e cs n result)
    {ps : List Place} {vs : List Val} (hv : ps.mapM (Place.read rs m E.w.stk (ofs (e : Int))) = some vs)
    (plain : ∀ k t, Place.stack k t ∈ ps → t = .Tint ∨ t = .Tlong ∨ t = .Tfloat ∨ t = .Tsingle) :
    vs.length = ps.length ∧ ∀ x ∈ vs.zip (ps.map (·.word s)), Rel E.w x.1 x.2 := by
  induction ps generalizing vs with
  | nil => cases hv; exact ⟨rfl,nofun⟩
  | cons q ps ih =>
    rw [List.mapM_cons] at hv
    obtain ⟨v,hq,hv⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨vs',hvs,hv⟩ := Option.bind_eq_some_iff.mp hv
    cases hv
    obtain ⟨hl,hr⟩ := ih hvs fun k t hm => plain k t (.tail _ hm)
    refine ⟨congrArg (· + 1) hl,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.place good hq fun k t he => plain k t (he ▸ .head _)
    · exact hr x hx

theorem Entered.seen (good : E.Good ge) (full : E.w.full = true) {rs m s e cs n result}
    (h : Entered E rs m s e cs n result) {ps : List Place} {vs : List Val}
    (hv : ps.mapM (Place.read rs m E.w.stk (ofs (e : Int))) = some vs)
    (plain : ∀ k t, Place.stack k t ∈ ps → t = .Tint ∨ t = .Tlong ∨ t = .Tfloat ∨ t = .Tsingle)
    {visible : Nat → Prop}
    (seen : ∀ x, (E.w.top - e + 8 ≤ x ∧ x < E.w.top) ∨ (∃ b a n, E.w.place b = some (a,n) ∧ a ≤ x ∧ x < a + n) →
      visible x) :
    Seen visible s.mem vs (ps.map (·.word s))
      (forget E.w.stk (Open.hidden (POfs.unsigned (ofs (e : Int)))) m) := by
  obtain ⟨hl,hr⟩ := h.arguments good hv plain
  refine ⟨by rw [hl, List.length_map],fun x hx => (hr x hx).shows,fun b o w hx i c hb => ?_⟩
  obtain ⟨hs,hm⟩ := h.byte good full (hr _ hx) hb
  exact ⟨seen _ (hs.imp_right fun ⟨a,n,h⟩ => ⟨b,a,n,h⟩),hm⟩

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
    exact .call (E := E.renew mm') t l a ⟨b.link,b.plain,b.clean,b.short,b.stale,b.wide⟩ asm ret (fr.renew mm') k room ih

theorem Stack.eight {E : Env} {m mm e cs args result} (h : Stack E m mm e cs args result) : 8 ≤ e ∨ e = 0 := by
  cases h with
  | base => exact .inr rfl
  | call => exact .inl (Nat.le_add_left _ _)

/-- Another memory outside of the program and its stack. -/
theorem Env.Good.renew {E : Env} {ge : genv} (good : E.Good ge) {mm : Machine.Mem}
    (h : ∀ a, a < E.w.top - E.w.depth ∨ E.w.top ≤ a → (∃ f ∈ E.table, ∃ x ∈ f.texts, E.bias + x.1 ≤ a ∧
      a < E.bias + x.1 + x.2.length) → mm a = E.entry.mem a) : (E.renew mm).Good ge := by
  refine ⟨good.fits,good.sound,good.found,good.distinct,good.foreign,good.entry,good.still,good.known,good.absent,good.joined,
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

/-- What is lost below the return address of a function at this position. -/
def Lost (e : Nat) (i : Int) : Bool := decide (i < POfs.unsigned (ofs (e : Int)))

/-- Memory after a call which changes no contents known to the program. -/
theorem call_memory {E : Env} (fits : E.w.Fits) {m e} {old mm : Machine.Mem} (hlow : e ≤ E.w.depth)
    (hm : MemRel E.w m old) (hd : Data E.w m old)
    (region : ∀ a, E.w.top - e ≤ a → a < E.w.top + 8 → mm a = old a)
    (data : ∀ b a n (i : Nat), E.w.place b = some (a,n) → Mem.perm m b i .Cur .Nonempty → mm (a+i) = old (a+i)) :
    MemRel E.w (forget E.w.stk (Lost e) m) mm ∧ Data E.w (forget E.w.stk (Lost e) m) mm ∧
      Above E m (forget E.w.stk (Lost e) m) old mm e := by
  have room := fits.room
  have limit := fits.limit
  have h0 := outer_eq
  have hu : POfs.unsigned (ofs (e : Int)) = outer - e := ofs_unsigned (by omega) (by omega)
  have cells : ∀ b o, b ≠ E.w.stk ∨ outer - e ≤ o → cell (forget E.w.stk (Lost e) m) b o = cell m b o := by
    intro b o ho
    unfold cell
    rw [forget_get, if_neg]
    rintro ⟨hb,hl⟩
    have := of_decide_eq_true hl
    rcases ho with ho | ho
    · exact ho hb
    · omega
  refine ⟨⟨fun b o p hp live => ?_,fun o ho => ?_⟩,
    ⟨hd.bounded,fun b a n hpl i live => ?_,hd.single,hd.inert,hd.rest,hd.frozen,
      fun b a n hpl o lo live => ?_,hd.made⟩,
    fun ch j v hj h8 hs hl => ?_,fun a h1 h2 => region a h1 (by omega),fun o h1 _ => cells _ o (.inr h1)⟩
  · have hc := hm.cells _ _ _ hp live
    by_cases hb : b = E.w.stk
    · subst hb
      by_cases hl : o < outer - e
      · have : cell (forget E.w.stk (Lost e) m) E.w.stk o = .Undef := by
          unfold cell
          rw [forget_get, if_pos ⟨rfl,decide_eq_true (by omega)⟩]
        rw [this]
        trivial
      · rw [cells _ o (.inr (by omega))]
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
      unfold World.addr at hp
      rw [if_neg hb] at hp
      obtain ⟨a,n,hpl,_,_,rfl⟩ := World.data_some hp
      rw [data _ _ _ _ hpl (by rw [Int.toNat_of_nonneg (by assumption)]; exact live hb)]
      exact hc
  · unfold cell
    rw [forget_get, if_pos ⟨rfl,decide_eq_true (by omega)⟩]
  · have hb : b ≠ E.w.stk := by
      intro e
      rw [e, fits.own] at hpl
      exact nomatch hpl
    rw [cells _ _ (.inl hb), data _ _ _ _ hpl live]
    exact hd.clean _ _ _ hpl i live
  · have hb : b ≠ E.w.stk := by
      intro e
      rw [e, fits.own] at hpl
      exact nomatch hpl
    rw [cells _ _ (.inl hb)]
    exact hd.header _ _ _ hpl o lo live
  · refine forget_loadv hl fun i h1 _ _ => decide_eq_false ?_
    rw [ofs_unsigned (by omega) (by omega)] at h1
    omega

/-- A function has returned to an active function or to the caller, with any
    known result. -/
theorem Stack.returned {E : Env} {ge : genv} (good : E.Good ge) {rs m m' s e cs v ra t} {sg : Signature} {y : Yield}
    (stack : Stack E m s.mem e cs 0 y) (wide : y.short = false) (low : e ≤ E.w.depth)
    (regs : RegRel E.w rs s.regs) (hsp : rs (.IR .RSP) = .Vptr E.w.stk (ofs (e : Int)))
    (known : Bank.Agree callee (bank rs s) cs)
    (top : Mem.loadv Mptr m (.Vptr E.w.stk (ofs (e : Int))) = some ra)
    (above : Above E m m' s.mem t.mem e) (mem : MemRel E.w m' t.mem) (bounded : Bounded m' E.w.stk)
    (data : Data E.w m' t.mem) (outside : E.Outside t.mem)
    (region : ∀ a, E.w.top - e ≤ a → a < E.w.top + 8 → t.mem a = s.mem a)
    (value : Rel E.w v (result sg t)) (tidy : y.clean = true → Clean E.w v (result sg t))
    (rip : t.rip = BitVec.ofNat 64 (read s.mem (s.regs rsp).toNat 8))
    (sp : t.regs rsp = s.regs rsp + 8) (kept : ∀ r ∈ callee, t.regs r = s.regs r) :
    Arrives E (.State (Pregmap.set .PC ra (Pregmap.set (.IR .RSP) (.Vptr E.w.stk (POfs.add (ofs (e : Int)) (POfs.repr 8)))
      (Pregmap.set (outcome sg) v (undef_caller_save_regs rs)))) m') t := by
  have fits := good.fits
  have room := fits.room
  have limit := fits.limit
  have h0 := outer_eq
  have hreg : s.regs rsp = BitVec.ofInt 64 ((E.w.top : Int) - (e : Int)) := by
    have := regs .RSP
    rw [hsp, Rel.stack, slot_ofs] at this
    exact this
  have hnat : (s.regs rsp).toNat = E.w.top - e := by rw [hreg]; exact position_toNat fits low
  have stack' := stack.above good above low
  have hw : s.regs rsp + 8 = BitVec.ofInt 64 ((E.w.top : Int) - ((e : Int) - 8)) := by
    rw [hreg]
    change BitVec.ofInt 64 _ + BitVec.ofInt 64 8 = _
    rw [← BitVec.ofInt_add]
    exact congrArg (BitVec.ofInt 64) (by omega)
  have hup : POfs.add (ofs (e : Int)) (POfs.repr 8) = ofs ((e : Int) - 8) := ofs_add _ _
  rw [hup]
  have keep : ∀ {r : Ireg}, num r ∈ callee → Pregmap.set .PC ra (Pregmap.set (.IR .RSP) (.Vptr E.w.stk (ofs ((e : Int) - 8)))
      (Pregmap.set (outcome sg) v (undef_caller_save_regs rs))) (.IR r) = rs (.IR r) := by
    intro r hr
    have h1 : r ≠ .RSP := fun e => callee_rsp hr (e ▸ rfl)
    have h2 : r ≠ .RAX := fun e => absurd (e ▸ hr) (by decide)
    have h3 : Preg.IR r ≠ outcome sg := by
      rcases (Open.outcome_cases sg).2 with e | e <;> rw [e]
      · exact fun e => h2 (Preg.IR.inj e)
      · exact nofun
    simp only [Pregmap.set, reduceCtorEq, Preg.IR.injEq, h1, h3, if_false]
    exact saved_same hr
  -- RAX holds the result or is undefined.
  have rax : Rel E.w (Pregmap.set (outcome sg) v (undef_caller_save_regs rs) (.IR .RAX)) (t.regs 0) ∧
      (y.clean = true → Clean E.w (Pregmap.set (outcome sg) v (undef_caller_save_regs rs) (.IR .RAX)) (t.regs 0)) := by
    unfold result at value tidy
    rcases (Open.outcome_cases sg).2 with e | e <;> rw [e] at value tidy ⊢
    · rw [if_neg nofun] at value tidy
      simp only [Pregmap.set, if_true]
      exact ⟨value,tidy⟩
    · simp only [Pregmap.set, reduceCtorEq, if_false]
      rw [others_lost (r := .RAX) (by decide) nofun]
      exact ⟨trivial,fun _ => ⟨trivial,trivial⟩⟩
  refine stack'.resume good (ra := ra) ?_ (if_pos rfl) rfl ?_ (sp.trans hw) ?_ ?_ rfl mem bounded data
    outside low ⟨fun r hr => (kept r hr).trans (known.1 r hr),fun r hr => (keep hr).trans (known.2 r hr)⟩
    rax.2 fun hs => nomatch wide.symm.trans hs
  · rcases stack.eight with h8 | rfl
    · exact above.asm _ _ _ (Nat.le_refl _) (.inl h8) (Int.le_of_eq mptr_size) top
    · exact above.asm _ _ _ (Nat.le_refl _) (.inr rfl) (Int.le_of_eq mptr_size) top
  · rw [rip, hnat]
    exact congrArg (BitVec.ofNat 64) (read_congr fun i hi => region _ (by omega) (by omega)).symm
  · intro r
    by_cases hr : num r ∈ callee
    · rw [keep hr, kept _ hr]
      exact regs r
    · by_cases h1 : r = .RSP
      · subst h1
        refine Rel.stack.mpr ?_
        rw [slot_ofs]
        exact sp.trans hw
      · by_cases h2 : r = .RAX
        · subst h2
          exact rax.1
        · have h3 : Preg.IR r ≠ outcome sg := by
            rcases (Open.outcome_cases sg).2 with e | e <;> rw [e]
            · exact fun e => h2 (Preg.IR.inj e)
            · exact nofun
          simp only [Pregmap.set, reduceCtorEq, Preg.IR.injEq, h1, h3, if_false]
          rw [others_lost hr h1]
          trivial
  · intro r
    simp only [Pregmap.set, reduceCtorEq, if_false]
    split
    · next hr =>
      unfold result at value
      rcases (Open.outcome_cases sg).2 with e | e <;> rw [e] at hr value
      · exact nomatch hr
      · cases hr
        exact value
    · rw [floats_lost]
      trivial

/-- The function has returned to an active function or to the caller. -/
theorem Entered.answered {E : Env} {ge : genv} (good : E.Good ge) {rs m s e cs v ra t sg y}
    (h : Entered E rs m s e cs 0 y) (wide : y.short = false) (top : Mem.loadv Mptr m (.Vptr E.w.stk (ofs (e : Int))) = some ra)
    (value : Rel E.w v (result sg t)) (tidy : y.clean = true → Clean E.w v (result sg t))
    (rip : t.rip = BitVec.ofNat 64 (read s.mem (s.regs rsp).toNat 8))
    (sp : t.regs rsp = s.regs rsp + 8) (kept : ∀ r ∈ callee, t.regs r = s.regs r)
    (region : ∀ a, E.w.top - e ≤ a → a < E.w.top + 8 → t.mem a = s.mem a)
    (data : ∀ b a n (i : Nat), E.w.place b = some (a,n) → Mem.perm m b i .Cur .Nonempty → t.mem (a+i) = s.mem (a+i))
    (good' : (E.renew t.mem).Good ge) :
    Arrives (E.renew t.mem) (Open.resumed (outcome sg) v ra E.w.stk (ofs (e : Int)) rs m) t := by
  obtain ⟨h1,h2,h3⟩ := call_memory good.fits h.low h.mem h.data region data
  exact Stack.returned (E := E.renew t.mem) good' (m' := forget E.w.stk (Lost e) m) (h.stack.renew t.mem) wide h.low h.regs h.sp h.kept top
    ⟨h3.asm,h3.bytes,h3.cells⟩ h1 h.bounded h2 (fun _ _ _ => rfl) region value tidy rip sp kept

/-- Code is still there after a call, if the call keeps it. -/
theorem Entered.renews {E : Env} {ge : genv} (good : E.Good ge) {rs m s e cs y} {mm : Machine.Mem}
    (h : Entered E rs m s e cs 0 y)
    (code : ∀ a, a < E.w.top - E.w.depth ∨ E.w.top ≤ a → (∃ f ∈ E.table, ∃ x ∈ f.texts, E.bias + x.1 ≤ a ∧
      a < E.bias + x.1 + x.2.length) → mm a = s.mem a) : (E.renew mm).Good ge := by
  refine good.renew fun a h1 h2 => (code a h1 h2).trans ?_
  obtain ⟨f,hf,y,hy,h3,h4⟩ := h2
  refine h.outside a h1 fun b x n hp => ?_
  have := good.constant f hf y hy (a - (E.bias + y.1)) (by omega) b x n hp
  omega

end LCC.Binary.Calls
