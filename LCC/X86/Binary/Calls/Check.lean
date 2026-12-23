/- Validate the object and the linked image of a program with calls against
   its expanded Asm. The check is static: one certificate per instruction
   and no execution, hence no fuel and no bound on recursion. Acceptance
   turns every terminating behavior of the expanded Asm semantics into a
   run of the bytes, with a trace fixed before the caller is known. -/
import LCC.X86.Binary.Calls.Start
import LCC.X86.AsmexpandProof.Behavior

namespace LCC.Binary.Calls

open Asm AsmexpandProof

/-! ## The checker -/

def certified (p : Asm.program) (T : List Fn) : Bool :=
  decide (T.map Fn.block).Nodup &&
    T.all (fun f => f.sound T && decide (f.lines.length < 2^64 ∧ f.addr + f.body.length ≤ 2^45)) &&
    T.any fun f => decide (f.id = p.prog_main ∧ f.args = 0)

/-- The certified table of all internal functions. -/
def table (u : Input) : Option (List Fn) :=
  match tabulate u (definedIds u.program) with
  | some T => if certified u.program T.val then some T.val else none
  | none => none

def check (name : Ident → String) (p : Asm.program) (obj exe : ByteArray) : Bool :=
  validate name p obj exe && (table ⟨name,p,obj,exe⟩).isSome

theorem table_sound {u : Input} {T : List Fn} (h : table u = some T) : Table u T := by
  unfold table at h
  split at h <;> try contradiction
  next T' _ =>
  split at h <;> try contradiction
  next hc =>
  cases h
  simp only [certified, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at hc
  exact ⟨T'.property.1,T'.property.2,hc.1.1,fun f hf => Fn.sound_sound (hc.1.2 f hf).1,
    fun f hf => (hc.1.2 f hf).2.1,hc.2,fun f hf => (hc.1.2 f hf).2.2⟩

/-- File contents, all function bodies and all certificates. -/
theorem check_sound {name p obj exe} (h : check name p obj exe = true) :
    Valid name p obj exe ∧ ∃ T, table ⟨name,p,obj,exe⟩ = some T ∧ Table ⟨name,p,obj,exe⟩ T := by
  obtain ⟨hv,ht⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨T,ht⟩ := Option.isSome_iff_exists.mp ht
  exact ⟨validate_sound hv,T,ht,table_sound ht⟩

/-! ## Stack depth -/

/-- Reachable from the startup state of the expanded semantics. -/
def Reached (p : Asm.program) (st : Asm.State) : Prop :=
  ∃ st₀, start p = some st₀ ∧ (semantics p).Star st₀ E0 st

/-- Bytes below the return slot that suffice for the whole execution. The
    full stack of the Asm semantics always does. -/
def Enough (p : Asm.program) (depth : Nat) : Prop :=
  (depth : Int) = outer ∨ (depth : Int) ≤ outer ∧ ∀ st, Reached p st → Shallow depth st

theorem Enough.full (p : Asm.program) : Enough p 8388600 := .inl (by decide)

/-- Distance of RSP below the return slot. -/
def used : Asm.State → Nat
  | .State rs _ =>
    match rs (.IR .RSP) with
    | .Vptr _ o => (ofs (-8) - o).toNat - 8
    | _ => 0

theorem used_shallow {d : Nat} {st : Asm.State} (h : used st ≤ d) : Shallow d st := by
  cases st with
  | State rs m =>
  intro b o hr
  unfold used at h
  simp only [hr] at h
  omega

/-- The largest distance during a complete execution. -/
def measure (ge : genv) : Nat → Asm.State → Option Nat
  | 0, _ => none
  | fuel+1, st =>
    match tick exec ge st with
    | none => some (used st)
    | some st' => (measure ge fuel st').map (max (used st))

def depthOf (p : Asm.program) (fuel : Nat) : Option Nat := do
  let st ← start p
  let d ← measure (Genv.globalenv p) fuel st
  if (d : Int) ≤ outer then some d else none

theorem measure_sound {ge : genv} {fuel st d} (h : measure ge fuel st = some d) {t : Trace} {u}
    (hs : Smallstep.Star Step ge st t u) : used u ≤ d := by
  induction fuel generalizing st d t with
  | zero => exact nomatch h
  | succ fuel ih =>
    rw [measure] at h
    split at h
    · next hn =>
      cases h
      cases hs with
      | refl => exact Nat.le_refl _
      | step one => rw [one.2] at hn; exact nomatch hn
    · next st' hn =>
      obtain ⟨d',hd,rfl⟩ := Option.map_eq_some_iff.mp h
      cases hs with
      | refl => exact Nat.le_max_left _ _
      | step one rest =>
        have := one.2
        rw [hn] at this
        cases this
        exact Nat.le_trans (ih hd rest) (Nat.le_max_right _ _)

theorem depthOf_sound {p : Asm.program} {fuel d} (h : depthOf p fuel = some d) : Enough p d := by
  simp only [depthOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨st,hs,d',hd,h⟩ := h
  split at h <;> try contradiction
  next hle =>
  cases h
  refine .inr ⟨hle,fun u hu => ?_⟩
  obtain ⟨st₀,hs',hstar⟩ := hu
  cases Option.some.inj (hs.symm.trans hs')
  exact used_shallow (measure_sound hd hstar)

/-! ## The outcome at the machine -/

/-- RSP is above the return slot, for the first time in a `Run`. -/
def Popped (s t : State) : Prop := t.regs rsp = s.regs rsp + 8

/-- What the machine caller observes. -/
structure Returned (n : Int32) (depth : Nat) (s t : State) : Prop where
  /-- EAX holds the result. -/
  value : low (t.regs 0) = n
  /-- Control is at the address found in the caller's return slot. -/
  rip : t.rip = BitVec.ofNat 64 (read s.mem (s.regs rsp).toNat 8)
  sp : t.regs rsp = s.regs rsp + 8
  /-- RBX, RBP and R12 to R15 have their entry values. -/
  kept : ∀ r ∈ callee, t.regs r = s.regs r
  /-- Only the stack region below the return slot was written. -/
  memory : ∀ a, a < (s.regs rsp).toNat - depth ∨ (s.regs rsp).toNat ≤ a → t.mem a = s.mem a

theorem env_stop {T b bias depth s} : (env T b bias depth s).Stop = Popped s := by
  funext t
  unfold Env.Stop Popped
  change (t.regs rsp = BitVec.ofNat 64 ((s.regs rsp).toNat + 8)) = _
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

/-- For every caller and every choice of undefined flags the bytes run to
    the caller's return address along the same link-time addresses. -/
def Completes (u : Input) (depth : Nat) (pcs : List Nat) (n : Int32) : Prop :=
  ∀ bias s, Caller u bias depth s → ∀ choices, ∃ t,
    Run (Popped s) choices s (loaded bias pcs) t ∧ Returned n depth s t

theorem exit_inv {rs m n} (h : exitResult (.State rs m) = some n) :
    rs .PC = Vnullptr ∧ rs (.IR .RAX) = .Vint n ∧ ∃ b, rs (.IR .RSP) = .Vptr b (POfs.repr stackSize) := by
  simp only [exitResult] at h
  split at h <;> try contradiction
  next b o hb =>
  split at h <;> try contradiction
  next hc =>
  simp only [result] at h
  split at h <;> try contradiction
  next hp =>
  split at h <;> try contradiction
  next r hr =>
  cases h
  exact ⟨hp,hr,b,by rw [hb, hc.2]⟩

theorem exit_deep {E : Env} {u n} (h : exitResult u = some n) : E.Deep u := by
  cases u with
  | State rs m =>
  obtain ⟨_,_,b,hb⟩ := exit_inv h
  refine .inr ?_
  intro b' o hr
  rw [hb] at hr
  cases hr
  change (ofs (-8) - ofs (-8)).toNat ≤ _
  rw [BitVec.sub_self]
  exact Nat.zero_le _

theorem Arrives.returned {T b bias depth s u t n} (h : Arrives (env T b bias depth s) u t)
    (exit : exitResult u = some n) : Returned n depth s t := by
  cases u with
  | State rs m =>
  obtain ⟨hpc,hax,_⟩ := exit_inv exit
  rcases h with ⟨f,k,l,A,e,cs,_,_,h⟩ | ⟨rs',m',he,h⟩
  · rw [h.pc] at hpc
    exact nomatch hpc
  · cases he
    have hv := h.regs .RAX
    rw [hax] at hv
    refine ⟨hv,h.rip,?_,h.kept,h.outside⟩
    have := h.stop
    rwa [env_stop] at this

/-- The main step: a complete Asm path fixes the outcome of every caller. -/
theorem Table.completes {u : Input} {T : List Fn} (h : Table u T) {depth : Nat} {st sts sf n}
    (hs : start u.program = some st) (path : Path (Genv.globalenv u.program) st sts sf)
    (exit : exitResult sf = some n) (hd : Enough u.program depth) :
    Completes u depth (trace T sts) n := by
  intro bias s caller choices
  have limit : (depth : Int) ≤ outer := by
    rcases hd with hd | hd
    · exact Int.le_of_eq hd
    · exact hd.1
  obtain ⟨b,good,hm⟩ := h.begins caller limit hs
  have deep : ∀ x ∈ sts, (env T b bias depth s).Deep x := by
    intro x hx
    rcases hd with hd | hd
    · exact .inl hd
    · refine .inr (hd.2 x ⟨st,hs,?_⟩)
      obtain ⟨xs,ys,rfl⟩ := List.append_of_mem hx
      exact path.split.1.star
  obtain ⟨t,ht,ha⟩ := path.follow good h.lengths (.inl hm) deep (exit_deep exit) choices
  have hr := ha.returned exit
  rw [env_stop] at ht
  exact ⟨t,ht.finish hr.sp,hr⟩

/-- No other trace, final state or result is possible. -/
theorem Completes.unique {u depth pcs n} (h : Completes u depth pcs n) {bias s}
    (caller : Caller u bias depth s) {choices ws t} (hr : Run (Popped s) choices s ws t) :
    ws = loaded bias pcs ∧ Returned n depth s t := by
  obtain ⟨t',ht,hret⟩ := h bias s caller choices
  obtain ⟨rfl,rfl⟩ := hr.unique ht
  exact ⟨rfl,hret⟩

/-- A run with a given trace and value of EAX exists exactly for the
    certified trace and result. -/
theorem Completes.iff_run {u depth pcs n} (h : Completes u depth pcs n) {bias s}
    (caller : Caller u bias depth s) (choices : Nat → Flags) {ws : List Word} {v : Int32} :
    (∃ t, Run (Popped s) choices s ws t ∧ low (t.regs 0) = v) ↔ ws = loaded bias pcs ∧ v = n := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨rfl,hr⟩ := h.unique caller ht
    exact ⟨rfl,hr.value⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨t,ht,hr⟩ := h bias s caller choices
    exact ⟨t,ht,hr.value⟩

/-! ## Composition with the expanded semantics -/

theorem terminates_path {p : Asm.program} {n : Int32}
    (h : ProgramBehaves (semantics p) (.Terminates E0 n)) :
    ∃ st sts sf, start p = some st ∧ Path (Genv.globalenv p) st sts sf ∧ exitResult sf = some n := by
  cases h with
  | program_runs st _ hi hb =>
    cases hb with
    | state_terminates _ sf _ hs hf =>
      obtain ⟨sts,hp⟩ := Path.of_star hs
      exact ⟨st,sts,sf,hi,hp,hf⟩

/-- Statement for integration. The behavior of the expanded program may be
    established in any way, for instance by the compiler's correctness. -/
theorem check_terminates {name p obj exe} {n : Int32} {depth : Nat}
    (hc : check name p obj exe = true)
    (hb : ProgramBehaves (semantics p) (.Terminates E0 n)) (hd : Enough p depth) :
    ∃ pcs, Completes ⟨name,p,obj,exe⟩ depth pcs n := by
  obtain ⟨_,T,_,h⟩ := check_sound hc
  obtain ⟨st,sts,sf,hs,hp,hx⟩ := terminates_path hb
  exact ⟨_,h.completes hs hp hx hd⟩

end LCC.Binary.Calls
