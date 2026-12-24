/- A certified program runs its bytes exactly as the expanded Asm runs. This
   is stated for a table and an entry state, whatever files they are from. -/
import LCC.X86.Binary.Calls.Start
import LCC.X86.Binary.Calls.Depth

namespace LCC.Binary.Calls

open Asm AsmexpandProof

/-- RSP is above the return slot, for the first time in a `Run`. -/
def Popped (s t : State) : Prop := t.regs rsp = s.regs rsp + 8

/-- What the machine caller observes. `data` are the addresses of the
    program's variables. -/
structure Returned (data : Nat → Prop) (n : Int32) (depth : Nat) (s t : State) : Prop where
  /-- EAX holds the result. -/
  value : low (t.regs 0) = n
  /-- Control is at the address found in the caller's return slot. -/
  rip : t.rip = BitVec.ofNat 64 (read s.mem (s.regs rsp).toNat 8)
  sp : t.regs rsp = s.regs rsp + 8
  /-- RBX, RBP and R12 to R15 have their entry values. -/
  kept : ∀ r ∈ callee, t.regs r = s.regs r
  /-- Only variables and the stack region below the return slot were
      written. -/
  memory : ∀ a, a < (s.regs rsp).toNat - depth ∨ (s.regs rsp).toNat ≤ a → ¬ data a → t.mem a = s.mem a

/-- Addresses of the variables in a table. -/
def Variable (V : List Var) (bias a : Nat) : Prop :=
  ∃ v ∈ V, bias + v.addr ≤ a ∧ a < bias + v.addr + v.size

theorem env_stop {T V b bias depth s full} : (env T V b bias depth s full).Stop = Popped s := by
  funext t
  unfold Env.Stop Popped
  change (t.regs rsp = BitVec.ofNat 64 ((s.regs rsp).toNat + 8)) = _
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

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

theorem Arrives.returned {T V b bias depth s full u t n} (h : Arrives (env T V b bias depth s full) u t)
    (exit : exitResult u = some n) : Returned (Variable V bias) n depth s t := by
  cases u with
  | State rs m =>
  obtain ⟨hpc,hax,_⟩ := exit_inv exit
  rcases h with ⟨f,k,l,A,e,cs,_,_,h⟩ | ⟨rs',m',he,h⟩ | ⟨rs',m',x,he,h⟩
  · rw [h.pc] at hpc
    exact nomatch hpc
  · cases he
    have hv := h.regs .RAX
    rw [hax] at hv
    refine ⟨hv,h.rip,?_,h.kept,fun a ha hd => h.outside a ha fun b' x k hp => ?_⟩
    · have := h.stop
      rwa [env_stop] at this
    · obtain ⟨v,hv,_,rfl,rfl⟩ := placed_inv hp
      have : ¬ (bias + v.addr ≤ a ∧ a < bias + v.addr + v.size) := fun h => hd ⟨v,hv,h⟩
      omega
  · cases he
    rw [h.pc] at hpc
    exact nomatch hpc

theorem Enough.limit {p : Asm.program} {depth : Nat} (h : Enough p depth) : (depth : Int) ≤ outer := by
  rcases h with h | h
  · exact Int.le_of_eq h
  · exact h.1

theorem Enough.deep {p : Asm.program} {depth : Nat} (h : Enough p depth) {st sts sf}
    (hs : start p = some st) (path : Path (Genv.globalenv p) st sts sf) {T V b bias s} :
    ∀ x ∈ sts, (env T V b bias depth s).Deep x := by
  intro x hx
  rcases h with h | h
  · exact .inl h
  · refine .inr (h.2 x ⟨st,hs,?_⟩)
    obtain ⟨xs,ys,rfl⟩ := List.append_of_mem hx
    exact path.split.1.star

theorem Safe.path {p : Asm.program} {T V} (h : Safe p T V) {st sts sf}
    (hs : start p = some st) (path : Path (Genv.globalenv p) st sts sf) :
    ∀ x ∈ sts, Guard T V (Genv.globalenv p) x := by
  intro x hx
  refine h x ⟨st,hs,?_⟩
  obtain ⟨xs,ys,rfl⟩ := List.append_of_mem hx
  exact path.split.1.star

/-- The main step: a complete Asm path fixes the outcome of every entry. -/
theorem Linked.completes {p : Asm.program} {T V} (h : Linked p T V) {depth : Nat} {st sts sf n}
    (hs : start p = some st) (path : Path (Genv.globalenv p) st sts sf)
    (exit : exitResult sf = some n) (hd : Enough p depth) (safe : Safe p T V) {bias s} (entry : Entry p T V bias depth s)
    (choices : Nat → Flags) : ∃ t, Run (Popped s) choices s (loaded bias (trace T sts)) t ∧
      Returned (Variable V bias) n depth s t := by
  obtain ⟨b,good,hm⟩ := h.begins entry hd.limit hs (full := false) nofun
  obtain ⟨t,ht,ha⟩ := path.follow good h.lengths (.inl hm) (hd.deep hs path) (exit_deep exit) (safe.path hs path) choices
  have hr := ha.returned exit
  rw [env_stop] at ht
  exact ⟨t,ht.finish hr.sp,hr⟩

theorem terminates_path {p : Asm.program} {n : Int32}
    (h : ProgramBehaves (semantics p) (.Terminates E0 n)) :
    ∃ st sts sf, start p = some st ∧ Path (Genv.globalenv p) st sts sf ∧ exitResult sf = some n := by
  cases h with
  | program_runs st _ hi hb =>
    cases hb with
    | state_terminates _ sf _ hs hf =>
      obtain ⟨sts,hp⟩ := Path.of_star hs
      exact ⟨st,sts,sf,hi,hp,hf⟩

/-! ## Certificates -/

/-- All conditions on a table that need no file. -/
def certified (p : Asm.program) (T : List Fn) (V : List Var) : Bool :=
  decide ((T.map Fn.block).Nodup ∧ (V.map Var.block).Nodup) &&
    T.all (fun f => f.sound T V && decide (f.lines.length < 2^64 ∧ (∀ x ∈ f.texts, x.1 + x.2.length ≤ 2^45) ∧
      (∀ f' ∈ T, f.block = f'.block ∨ Separate f.addr f.body.length f'.addr f'.body.length) ∧
      ∀ x ∈ f.texts, ∀ v ∈ V, Separate x.1 x.2.length v.addr v.size)) &&
    (let P := (T.flatMap Fn.pool).eraseDups; P.all (fun x => decide (
      (∀ g ∈ T, Separate x.1 x.2.length g.addr g.body.length) ∧
      ∀ y ∈ P, x = y ∨ Separate x.1 x.2.length y.1 y.2.length)) &&
      T.all fun f => f.imports.all fun x => match x.helper with
        | some k => decide (k.Sound f x)
        | none => P.all fun c => decide (x.addr < c.1 ∨ c.1 + c.2.length ≤ x.addr)) &&
    T.all (fun f => f.imports.all fun x => decide (x.addr ≤ 2^45 ∧
      (∀ g ∈ T, x.addr < g.addr ∨ g.addr + g.body.length ≤ x.addr) ∧
      ∀ g ∈ T, ∀ y ∈ g.imports, x.block = y.block → x = y)) &&
    T.all (fun f => let n := f.body.length; f.lines.all fun l => l.emits.all fun k => decide (k < n)) &&
    V.all (fun v => decide (contents (named T V) v.init = some v.pieces ∧ v.addr + v.size ≤ 2^45 ∧ 0 < v.addr ∧
      ∀ v' ∈ V, v.block = v'.block ∨ Separate v.addr v.size v'.addr v'.size ∨
        v.shared = true ∧ v'.shared = true ∧ v.meets v' = true)) &&
    V.all (fun v => !v.shared || match Genv.find_var_info (Genv.globalenv p) v.block with
      | some g => g.gvar_readonly
      | none => true) &&
    T.any fun f => decide (f.id = p.prog_main ∧ f.args = 0 ∧ rsp ∉ f.given ∧ f.brief = [])

theorem certified_sound {p : Asm.program} {T V} (h : certified p T V = true)
    (functions : ∀ f ∈ T, ∃ fn, Genv.find_symbol (Genv.globalenv p) f.id = some f.block ∧
      Genv.find_funct_ptr (Genv.globalenv p) f.block = some (.Internal fn) ∧ fn.fn_code = f.code)
    (variables : ∀ v ∈ V, v.Holds p)
    (imports : ∀ f ∈ T, ∀ x ∈ f.imports, Genv.find_symbol (Genv.globalenv p) x.id = some x.block ∧
      Genv.find_funct_ptr (Genv.globalenv p) x.block = some (.External x.ef)) : Linked p T V := by
  simp only [certified, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,hT⟩,hP,hH⟩,hX⟩,hL⟩,hV⟩,hR⟩,hm⟩ := h
  have mem : ∀ {g : Fn}, g ∈ T → ∀ {y}, y ∈ g.pool → y ∈ (T.flatMap Fn.pool).eraseDups := fun hg _ hy =>
    List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,hg,hy⟩)
  exact ⟨functions,variables,fun v hv => (hV v hv).1,h1,fun f hf => (hT f hf).2.2.2.1,fun v hv => (hV v hv).2.2.2,
    fun v hv hs g hg => by
      have := hR v hv
      rwa [hs, hg] at this,h2,
    fun f hf => (hT f hf).2.2.2.2,
    fun f hf x hx => by
      have h := hP x (mem hf hx)
      exact ⟨h.1,fun g hg y hy => h.2 y (mem hg hy)⟩,
    fun f hf => Fn.sound_sound (hT f hf).1,fun f hf => (hT f hf).2.1,hm,fun f hf => (hT f hf).2.2.1,
    fun v hv => (hV v hv).2.1,fun v hv => (hV v hv).2.2.1,imports,hX,
    fun f hf x hx => by
      have h := hH f hf x hx
      cases hk : x.helper with
      | some k => rw [hk] at h; exact of_decide_eq_true h
      | none =>
        rw [hk] at h
        intro g hg c hc
        simp only [List.all_eq_true, decide_eq_true_eq] at h
        exact h c (mem hg hc),hL⟩

end LCC.Binary.Calls
