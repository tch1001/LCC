/-
  The rights that Linux gives to the process of an executable file.

  `Elf.pages P f N top sp`: the pages of `P` bytes that have a byte of a
  segment get the rights of the segment, and the process may use the stack,
  from `N` bytes below its first stack pointer `sp` to `top`, with the
  arguments of the program and its environment above `sp`. These rights are
  enough for the theorems about processes (`pages_rights`), if there is one
  more page of room between the program and the stack. What else the kernel maps
  does no harm, unless it is just below the stack or at address 0
  (`Rights.union`).

  `linux_run` and `linux_heap_run` are about the process at any time, whether
  it ends or not: what it wrote is the beginning of what the program writes.

  `linux_process`, `linux_units_process`, `linux_heap_process` and
  `linux_units_heap_process` put these together: a C program in a process with
  the rights `Elf.linux`, for any size of the stack, with nothing left to show
  about `Rights` or about the layout of the file. `linux_process_run` and
  `linux_heap_process_run` are about the process at any time.

  `Elf.starts`: a first state as `Elf.Started` describes it exists for each
  file that the writer accepts and each stack of at most `2 ^ 46` bytes
  (`executable_starts` and the same for the other three compilers).
  `executable_margin`: each program that is compiled has a margin. So
  `linux_program` and `linux_heap_program` have one premise, that the compiler
  wrote the file.
-/
import LCC.AArch64.LinuxProcess

namespace LCC.AArch64.Machine

/-- The page of `P` bytes that has the address `x` meets the segment, which
    gives the right number `bit`. -/
def Elf.Segment.maps (P : Nat) (g : Segment) (bit : Nat) (x : Address) : Prop :=
  g.flags.testBit bit = true ∧ g.address < x.toNat / P * P + P ∧ x.toNat / P * P < g.address + g.size

/-- The rights of a process that Linux makes of `f`, with pages of `P` bytes. -/
def Elf.pages (P : Nat) (f : ByteArray) (N top : Nat) (sp : Address) : Zones where
  readable x := (∃ e, parse f = some e ∧ ∃ g ∈ e.segments, g.maps P 2 x) ∨ sp.toNat ≤ x.toNat + N ∧ x.toNat < top
  writable x := (∃ e, parse f = some e ∧ ∃ g ∈ e.segments, g.maps P 1 x) ∨ sp.toNat ≤ x.toNat + N ∧ x.toNat < top
  executable x := ∃ e, parse f = some e ∧ ∃ g ∈ e.segments, g.maps P 0 x

/-- The sizes of pages that Linux has on AArch64. -/
def PageSize (P : Nat) : Prop := P = 4096 ∨ P = 16384 ∨ P = 65536

def Zones.union (z z' : Zones) : Zones where
  readable x := z.readable x ∨ z'.readable x
  writable x := z.writable x ∨ z'.writable x
  executable x := z.executable x ∨ z'.executable x

/-- No rights. -/
def Zones.empty : Zones := ⟨fun _ => False, fun _ => False, fun _ => False⟩

/-- The rights of a process on Linux: those of `Elf.pages`, and `other` for
    what else the kernel maps. -/
abbrev Elf.linux (P : Nat) (f : ByteArray) (N top : Nat) (sp : Address) (other : Zones) : Zones :=
  (Elf.pages P f N top sp).union other

namespace Elf

variable {P N G top : Nat} {f : ByteArray} {s : MState} {g : Segment} {bit : Nat} {x : Address}

theorem Segment.permits.maps (h : g.permits bit x) (page : PageSize P) : g.maps P bit x := by
  obtain ⟨flag, low, high⟩ := h
  refine ⟨flag, ?_, ?_⟩ <;> rcases page with rfl | rfl | rfl <;> omega

theorem apart {R : Segment → Segment → Prop} (sym : ∀ a b, R a b → R b a) {l : List Segment} (h : l.Pairwise R) {a b : Segment}
    (ha : a ∈ l) (hb : b ∈ l) : a = b ∨ R a b := by
  induction h with
  | nil => cases ha
  | cons h _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact .inl rfl
    · exact .inr (h _ hb')
    · exact .inr (sym _ _ (h _ ha'))
    · exact ih ha' hb'

/-- A page belongs to one segment only. So it does not matter in which order
    Linux maps them. -/
theorem maps_one (ok : checkPages f = true) (page : PageSize P) {e : Executable} (he : parse f = some e) {a b : Segment} (ha : a ∈ e.segments)
    (hb : b ∈ e.segments) {i j : Nat} (h : a.maps P i x) (h' : b.maps P j x) : a = b := by
  rw [checkPages, he] at ok
  simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨-, l, u⟩ := h
  obtain ⟨-, l', u'⟩ := h'
  rcases apart (fun _ _ => Or.symm) ok.2 ha hb with same | h
  · exact same
  · rcases page with rfl | rfl | rfl <;> omega

theorem byte_range {x : Nat} {v : BitVec 8} (h : g.byte f x = some v) : g.address ≤ x ∧ x < g.address + g.size := by
  unfold Segment.byte at h
  split at h
  · assumption
  · contradiction

/-- An address has its byte from one segment. -/
theorem byte_one {l : List Segment} {x : Nat} {v : BitVec 8}
    (apart : l.Pairwise fun a b => a.address + a.size ≤ b.address ∨ b.address + b.size ≤ a.address) (hg : g ∈ l)
    (h : g.byte f x = some v) : l.findSome? (·.byte f x) = some v := by
  induction apart with
  | nil => contradiction
  | @cons a l other _ ih =>
    rw [List.findSome?_cons]
    rcases List.mem_cons.mp hg with rfl | hg
    · rw [h]
    · cases h' : a.byte f x with
      | none => exact ih hg
      | some w =>
        have := byte_range h
        have := byte_range h'
        rcases other g hg with o | o <;> omega

/-- **Linux can start the file**, with any stack of at most `2 ^ 46` bytes: the
    segments are apart, and they end below the stack. -/
theorem starts (pages : checkPages f = true) (room : checkRoom f = true) (le : N ≤ 2 ^ 46) : ∃ s, Started f N s := by
  cases he : parse f with
  | none => rw [checkPages, he] at pages; contradiction
  | some e =>
    rw [checkPages, he] at pages
    rw [checkRoom, he] at room
    simp only [Option.any_some, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at pages room
    have apart : e.segments.Pairwise fun a b => a.address + a.size ≤ b.address ∨ b.address + b.size ≤ a.address :=
      pages.2.imp fun h => h.imp (fun h => by omega) (fun h => by omega)
    let s : MState := ⟨fun _ => 0, BitVec.ofNat 64 (2 ^ 47), BitVec.ofNat 64 e.entry, fun _ => 0, ⟨false, false, false, false⟩,
      fun x => (e.segments.findSome? (·.byte f x.toNat)).getD 0⟩
    refine ⟨s, ⟨e, he, rfl, fun g hg => ⟨?_, fun x v hv => ?_⟩⟩, show (BitVec.ofNat 64 (2 ^ 47)).toNat % 16 = 0 by decide⟩
    · have := room g hg
      change g.address + g.size + N ≤ (BitVec.ofNat 64 (2 ^ 47)).toNat
      rw [show (BitVec.ofNat 64 (2 ^ 47)).toNat = 2 ^ 47 by decide]
      omega
    · change (e.segments.findSome? (·.byte f x.toNat)).getD 0 = v
      rw [byte_one apart hg hv]
      rfl

end Elf
end LCC.AArch64.Machine

namespace LCC.AArch64.Executable
open Machine

variable {P N G top : Nat} {f : ByteArray} {s : MState} {zones : Zones}

/-- **What Linux gives to a process is enough.** -/
theorem pages_rights (ok : Elf.checkPages f = true) (page : PageSize P) (started : Elf.Started f (N + G + P) s) (above : s.sp.toNat ≤ top) :
    Rights f N G s.sp (Elf.pages P f N top s.sp) := by
  obtain ⟨⟨e, he, -, segments⟩, -⟩ := started
  rw [Elf.checkPages, he] at ok
  simp only [Option.any_some, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨some_, ok⟩, -⟩ := ok
  have wide : ∀ {bit : Nat} {x : Address}, (∃ e, Elf.parse f = some e ∧ ∃ g ∈ e.segments, g.permits bit x) →
      ∃ e, Elf.parse f = some e ∧ ∃ g ∈ e.segments, g.maps P bit x := fun ⟨e, he, g, hg, h⟩ => ⟨e, he, g, hg, h.maps page⟩
  have free : ∀ {bit : Nat} {x : Address}, s.sp.toNat ≤ x.toNat + (N + G) →
      ¬ ∃ e, Elf.parse f = some e ∧ ∃ g ∈ e.segments, g.maps P bit x := by
    rintro bit x low ⟨e', he', g, hg, -, -, upper⟩
    cases he.symm.trans he'
    have := (segments g hg).1
    rcases page with rfl | rfl | rfl <;> omega
  refine ⟨⟨fun x h => h.imp wide (.imp_right (Nat.lt_of_lt_of_le · above)), fun x h => h.imp wide (.imp_right (Nat.lt_of_lt_of_le · above)), fun x h => wide h⟩,
    fun x low below => ⟨fun h => h.elim (free low) (by omega), fun h => h.elim (free low) (by omega)⟩, ?_⟩
  rintro (⟨e', he', g, hg, -, lower, -⟩ | ⟨low, -⟩)
  · cases he.symm.trans he'
    have := (ok g hg).1
    rw [show (0 : Address).toNat = 0 from rfl] at lower
    rcases page with rfl | rfl | rfl <;> omega
  · cases h : e.segments with
    | nil => rw [h] at some_; contradiction
    | cons g l =>
      have hg : g ∈ e.segments := by rw [h]; exact List.mem_cons_self
      have := (segments g hg).1
      have := (ok g hg).1
      rw [show (0 : Address).toNat = 0 from rfl] at low
      omega

/-- Other parts of the memory do no harm, if they are not just below the stack
    or at address 0. -/
theorem Rights.union (rights : Rights f N G s.sp zones) {other : Zones} (null : ¬ other.writable 0)
    (room : ∀ x : Address, s.sp.toNat ≤ x.toNat + (N + G) → x.toNat + N < s.sp.toNat → ¬ other.readable x ∧ ¬ other.writable x) :
    Rights f N G s.sp (zones.union other) where
  le := ⟨fun x h => .inl (rights.le.readable x h), fun x h => .inl (rights.le.writable x h), fun x h => .inl (rights.le.executable x h)⟩
  room x low below := ⟨fun h => h.elim (rights.room x low below).1 (room x low below).1, fun h => h.elim (rights.room x low below).2 (room x low below).2⟩
  null h := h.elim rights.null null

/-! ## Unfinished executions -/

open Smallstep Follow

variable [abi : ABI] [CompilerOptions] [SimplExpr.FreshIdentOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle]
  [Linearize.EnumerationOracle] [Allocation.RegallocOracle]
variable {syms : Asmgen.Symbols} {size : Nat} {p : Csyntax.program} {check : Bool} {symbols : Senv.T} {t : Trace} {u : MState}

attribute [local instance] SystemCalls.externalCalls Complements.strategyDecisions Elf.caller

omit abi [CompilerOptions] [SimplExpr.FreshIdentOracle] [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
theorem run_begins {Bad : MState → Prop} (safe : Complements.Satisfies (Csem.semantics p) not_wrong)
    (all : ∀ {b}, ProgramBehaves (running zones symbols s) b →
      ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧ Cut zones symbols s Bad b b')
    (run : (running zones symbols s).Star s t u) : ∃ b, ProgramBehaves (ending (Csem.semantics p)) b ∧ behavior_prefix t b := by
  obtain ⟨b, hb⟩ := state_behaves_exists (L := running zones symbols s) u
  obtain ⟨b', source, (rfl | ⟨_, rfl, -⟩) | ⟨t', _, e, ⟨b₁, rfl⟩, -⟩⟩ := all
    (.program_runs (L := running zones symbols s) s _ rfl (state_behaves_app (running zones symbols s) run hb))
  · exact ⟨_, source, b, rfl⟩
  · exact (csem_safe safe _ source).elim
  · have : ∃ v, t' = t ** v := by
      cases b <;> cases e
      exact ⟨_, rfl⟩
    obtain ⟨v, rfl⟩ := this
    exact ⟨_, source, _, behavior_app_assoc _ _ _⟩

/-- **At any time**, the process has done the beginning of what the program
    does, if the program has no undefined behavior. This holds for each size of
    the stack, and also for programs that never end. -/
theorem linux_run (h : transf_c_executable syms size p check = .ok f) (free : margin syms p = some G)
    (al : N % 16 = 0) (started : Elf.Started f (N + G) s) (rights : Rights f N G s.sp zones)
    (safe : Complements.Satisfies (Csem.semantics p) not_wrong) (run : (running zones symbols s).Star s t u) :
    ∃ b, ProgramBehaves (ending (Csem.semantics p)) b ∧ behavior_prefix t b :=
  run_begins safe (linux_overflow h free al started rights) run

/-- The same with a heap. -/
theorem linux_heap_run (h : transf_c_heap syms size p check = .ok f) (free : margin syms p = some G)
    (al : N % 16 = 0) (started : Elf.Started f (N + G) s) (rights : Rights f N G s.sp zones)
    (safe : Complements.Satisfies (Csem.semantics p) not_wrong) (run : (running zones symbols s).Star s t u) :
    ∃ b, ProgramBehaves (ending (Csem.semantics p)) b ∧ behavior_prefix t b :=
  run_begins safe (linux_heap h free al started rights) run

/-! ## The margin exists

`margin syms p = some G` is a premise of the theorems for any stack. It is not
an assumption: the compiler computes `G`, and it does so for every program
that it compiles. -/

omit abi [CompilerOptions] [SimplExpr.FreshIdentOracle] [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
theorem forall2_mem {A B : Type} {R : A → B → Prop} {l : List A} {l' : List B} (h : ListForall2 R l l') {y : B} (hy : y ∈ l') :
    ∃ x ∈ l, R x y := by
  induction h with
  | nil => cases hy
  | cons r _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, r⟩
    · obtain ⟨x, hx, r⟩ := ih hy
      exact ⟨x, List.mem_cons_of_mem _ hx, r⟩

omit abi [CompilerOptions] [SimplExpr.FreshIdentOracle] [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
/-- Stacking gives no function a negative frame. -/
theorem stacked_size {a : Archi.AbiKind} {q : Linear.program} {mp : Mach.program}
    (stacked : Stacking.transf_program (abi := ⟨a⟩) q = .ok mp) {id : Ident} {g : Mach.Function}
    (mem : (id, Globdef.Gfun (.Internal g)) ∈ mp.prog_defs) : 0 ≤ g.fn_stacksize := by
  obtain ⟨⟨_, d⟩, -, -, m⟩ := forall2_mem (match_transform_partial_program _ _ _ stacked).1 mem
  cases m with
  | @fun_def _ fd _ _ h =>
    cases fd with
    | External ef => cases h
    | Internal g₀ =>
      cases e : Stacking.transf_function (abi := ⟨a⟩) g₀ with
      | error _ => simp [Stacking.transf_fundef, transf_partial_fundef, e, bind, Res.bind] at h
      | ok g₁ =>
        simp [Stacking.transf_fundef, transf_partial_fundef, e, bind, Res.bind] at h
        subst h
        unfold Stacking.transf_function at e
        dsimp only at e
        split at e
        · cases e
        · split at e
          · cases e
          · cases e
            have := Stacklayout.frame_env_range (Bounds.function_bounds (abi := ⟨a⟩) g₀)
            have := (Bounds.function_bounds (abi := ⟨a⟩) g₀).bound_stack_data_pos
            dsimp only at *
            omega

omit abi [CompilerOptions] [SimplExpr.FreshIdentOracle] [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
theorem largestFrame_some {a : Archi.AbiKind} {mp : Mach.program}
    (pos : ∀ id g, (id, Globdef.Gfun (.Internal g)) ∈ mp.prog_defs → 0 ≤ g.fn_stacksize) : ∃ F, largestFrame a mp = some F := by
  unfold largestFrame
  generalize mp.prog_defs = l at pos
  induction l with
  | nil => exact ⟨0, rfl⟩
  | cons d l ih =>
    obtain ⟨F, hF⟩ := ih fun id g m => pos id g (List.mem_cons_of_mem _ m)
    rw [List.foldr_cons, hF]
    obtain ⟨id, d⟩ := d
    cases d with
    | Gvar v => exact ⟨F, rfl⟩
    | Gfun fd =>
      cases fd with
      | External ef => exact ⟨F, rfl⟩
      | Internal g =>
        have := pos id g List.mem_cons_self
        have extra : 0 ≤ Expand.extra a g.fn_sig := by
          rcases Expand.extra_cases a g.fn_sig with e | e <;> rw [e] <;> decide
        exact ⟨_, by dsimp only; rw [if_pos (by omega)]; rfl⟩

omit abi [CompilerOptions] [SimplExpr.FreshIdentOracle] [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
theorem stacked_margin {a : Archi.AbiKind} {q : Linear.program} {mp : Mach.program}
    (stacked : Stacking.transf_program (abi := ⟨a⟩) q = .ok mp) : ∃ G, linearMargin a q = some G := by
  obtain ⟨F, hF⟩ := largestFrame_some (a := a) fun id g m => stacked_size stacked m
  exact ⟨_, by simp only [linearMargin, stacked, hF]; rfl⟩

theorem linear_margin {q : Linear.program} (h : ofLinear syms size q check = .ok f) : ∃ G, linearMargin abi.kind q = some G := by
  obtain ⟨xp, r, h, -, -⟩ := ofLinear_ok.mp h
  obtain ⟨code, -⟩ := MachineBackend.compile_parts h
  obtain ⟨mp, tp, stacked, -⟩ := ExpandedBackend.compile_inv code
  exact stacked_margin stacked

theorem linear_heap_margin {q : Linear.program} (h : ofLinearHeap syms size q check = .ok f) :
    ∃ G, linearMargin abi.kind q = some G := by
  obtain ⟨xp, r, h, -, -⟩ := ofLinearHeap_ok.mp h
  obtain ⟨code, -⟩ := MachineBackend.compile_parts h
  obtain ⟨mp, tp, stacked, -⟩ := ExpandedBackend.compile_inv code
  exact stacked_margin stacked

/-- **Each program that is compiled has a margin.** -/
theorem executable_margin (h : transf_c_executable syms size p check = .ok f) : ∃ G, margin syms p = some G := by
  obtain ⟨q, lowered, h⟩ := Target.bind_ok.mp h
  obtain ⟨G, hG⟩ := linear_margin h
  exact ⟨G, by simp only [margin, lowered]; exact hG⟩

theorem heap_margin (h : transf_c_heap syms size p check = .ok f) : ∃ G, margin syms p = some G := by
  obtain ⟨q, lowered, h⟩ := Target.bind_ok.mp h
  obtain ⟨G, hG⟩ := linear_heap_margin h
  exact ⟨G, by simp only [margin, lowered]; exact hG⟩

theorem units_margin {ps : NList Csyntax.program} (h : transf_c_units syms size ps check = .ok f) (linked : link_list ps = some p) :
    ∃ G, unitsMargin syms ps = some G := by
  obtain ⟨q, lowered, h, -⟩ := units_linear h linked
  obtain ⟨G, hG⟩ := linear_margin h
  exact ⟨G, by simp only [unitsMargin, lowered]; exact hG⟩

theorem units_heap_margin {ps : NList Csyntax.program} (h : transf_c_units_heap syms size ps check = .ok f)
    (linked : link_list ps = some p) : ∃ G, unitsMargin syms ps = some G := by
  obtain ⟨q, lowered, h, -⟩ := units_linear_heap h linked
  obtain ⟨G, hG⟩ := linear_heap_margin h
  exact ⟨G, by simp only [unitsMargin, lowered]; exact hG⟩

/-! ## The process that Linux makes

The theorems of `LinuxProcess` are about any rights that satisfy `Rights`.
Here they are about the rights that a process on Linux has: the pages of the
file, the stack, and what else the kernel maps (`other`: the vDSO and its
data). Nothing is left to know about `Rights` or about the layout of the file. -/

/-- What the kernel maps besides the file and the stack is not at address 0,
    and not in the `G` bytes below the `N` bytes of stack. -/
structure Aside (N G : Nat) (sp : Address) (other : Zones) : Prop where
  null : ¬ other.writable 0
  room : ∀ x : Address, sp.toNat ≤ x.toNat + (N + G) → x.toNat + N < sp.toNat → ¬ other.readable x ∧ ¬ other.writable x

omit abi [CompilerOptions] [SimplExpr.FreshIdentOracle] [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
theorem Aside.empty {sp : Address} : Aside N G sp .empty := ⟨id, fun _ _ _ => ⟨id, id⟩⟩

variable {ps : NList Csyntax.program} {q : Linear.program} {other : Zones} {b : ProgramBehavior}

omit [CompilerOptions] [SimplExpr.FreshIdentOracle] [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
theorem linear_pages (h : ofLinear syms size q check = .ok f) : Elf.checkPages f = true :=
  let ⟨_, _, _, _, written⟩ := ofLinear_ok.mp h
  Elf.write_pages written

omit [CompilerOptions] [SimplExpr.FreshIdentOracle] [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
theorem linear_heap_pages (h : ofLinearHeap syms size q check = .ok f) : Elf.checkPages f = true :=
  let ⟨_, _, _, _, written⟩ := ofLinearHeap_ok.mp h
  Elf.write_pages written

/-- Each file that the compiler writes can be mapped page by page: no page has
    bytes of two segments, and none is at address 0. -/
theorem executable_pages (h : transf_c_executable syms size p check = .ok f) : Elf.checkPages f = true :=
  let ⟨_, _, h⟩ := Target.bind_ok.mp h
  linear_pages h

theorem heap_pages (h : transf_c_heap syms size p check = .ok f) : Elf.checkPages f = true :=
  let ⟨_, _, h⟩ := Target.bind_ok.mp h
  linear_heap_pages h

theorem units_pages (h : transf_c_units syms size ps check = .ok f) (linked : link_list ps = some p) : Elf.checkPages f = true :=
  let ⟨_, _, h, _⟩ := units_linear h linked
  linear_pages h

theorem units_heap_pages (h : transf_c_units_heap syms size ps check = .ok f) (linked : link_list ps = some p) : Elf.checkPages f = true :=
  let ⟨_, _, h, _⟩ := units_linear_heap h linked
  linear_heap_pages h

omit [CompilerOptions] [SimplExpr.FreshIdentOracle] [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
theorem linear_starts (h : ofLinear syms size q check = .ok f) {M : Nat} (le : M ≤ 2 ^ 46) : ∃ s, Elf.Started f M s :=
  let ⟨_, _, _, _, written⟩ := ofLinear_ok.mp h
  Elf.starts (Elf.write_pages written) (Elf.write_room written) le

omit [CompilerOptions] [SimplExpr.FreshIdentOracle] [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
theorem linear_heap_starts (h : ofLinearHeap syms size q check = .ok f) {M : Nat} (le : M ≤ 2 ^ 46) : ∃ s, Elf.Started f M s :=
  let ⟨_, _, _, _, written⟩ := ofLinearHeap_ok.mp h
  Elf.starts (Elf.write_pages written) (Elf.write_room written) le

/-- **Linux can start each file that the compiler writes**, with any stack of
    at most `2 ^ 46` bytes. So the theorems about processes are not empty. -/
theorem executable_starts (h : transf_c_executable syms size p check = .ok f) {M : Nat} (le : M ≤ 2 ^ 46) : ∃ s, Elf.Started f M s :=
  let ⟨_, _, h⟩ := Target.bind_ok.mp h
  linear_starts h le

theorem heap_starts (h : transf_c_heap syms size p check = .ok f) {M : Nat} (le : M ≤ 2 ^ 46) : ∃ s, Elf.Started f M s :=
  let ⟨_, _, h⟩ := Target.bind_ok.mp h
  linear_heap_starts h le

theorem units_starts (h : transf_c_units syms size ps check = .ok f) (linked : link_list ps = some p) {M : Nat} (le : M ≤ 2 ^ 46) :
    ∃ s, Elf.Started f M s :=
  let ⟨_, _, h, _⟩ := units_linear h linked
  linear_starts h le

theorem units_heap_starts (h : transf_c_units_heap syms size ps check = .ok f) (linked : link_list ps = some p) {M : Nat}
    (le : M ≤ 2 ^ 46) : ∃ s, Elf.Started f M s :=
  let ⟨_, _, h, _⟩ := units_linear_heap h linked
  linear_heap_starts h le

omit abi [CompilerOptions] [SimplExpr.FreshIdentOracle] [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
/-- The rights of the process are enough. The file has `N + G` bytes and a page
    between its last byte and the first stack pointer. -/
theorem linux_rights (ok : Elf.checkPages f = true) (page : PageSize P) (started : Elf.Started f (N + G + P) s) (above : s.sp.toNat ≤ top)
    (aside : Aside N G s.sp other) : Rights f N G s.sp (Elf.linux P f N top s.sp other) :=
  (pages_rights ok page started above).union aside.null aside.room

/-- **A C program in a process on Linux, with any stack.** The process does
    what the program does, with fewer undefined behaviors, or it does the
    beginning of that and then an instruction accesses memory that the process
    does not have, because the program needs more than `N` bytes of stack. No
    premise about the size of the stack that the program needs: it may call
    itself and call through pointers. -/
theorem linux_process (h : transf_c_executable syms size p check = .ok f) (free : margin syms p = some G)
    (page : PageSize P) (al : N % 16 = 0) (started : Elf.Started f (N + G + P) s) (above : s.sp.toNat ≤ top)
    (aside : Aside N G s.sp other) (hb : ProgramBehaves (running (Elf.linux P f N top s.sp other) symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧
      Cut (Elf.linux P f N top s.sp other) symbols s
        (fun u => Overflows f N (N + G) s.sp u ∧ ¬ Allowed (Elf.linux P f N top s.sp other) u) b b' :=
  linux_overflow_signal h free al (started_less started (Nat.le_add_right ..)) (linux_rights (executable_pages h) page started above aside) hb

/-- The same for units that are compiled one by one and linked. -/
theorem linux_units_process (h : transf_c_units syms size ps check = .ok f) (linked : link_list ps = some p)
    (free : unitsMargin syms ps = some G) (page : PageSize P) (al : N % 16 = 0) (started : Elf.Started f (N + G + P) s)
    (above : s.sp.toNat ≤ top) (aside : Aside N G s.sp other)
    (hb : ProgramBehaves (running (Elf.linux P f N top s.sp other) symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧
      Cut (Elf.linux P f N top s.sp other) symbols s
        (fun u => Overflows f N (N + G) s.sp u ∧ ¬ Allowed (Elf.linux P f N top s.sp other) u) b b' :=
  linux_units_signal h linked free al (started_less started (Nat.le_add_right ..)) (linux_rights (units_pages h linked) page started above aside) hb

/-- **The same for a program that calls `malloc` and `free`.** The process may
    also end in a call of `malloc`, when the arena has no room. -/
theorem linux_heap_process (h : transf_c_heap syms size p check = .ok f) (free : margin syms p = some G)
    (page : PageSize P) (al : N % 16 = 0) (started : Elf.Started f (N + G + P) s) (above : s.sp.toNat ≤ top)
    (aside : Aside N G s.sp other) (hb : ProgramBehaves (running (Elf.linux P f N top s.sp other) symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧
      Cut (Elf.linux P f N top s.sp other) symbols s
        (fun u => Exhausted f N (N + G) s.sp u ∧ ¬ Allowed (Elf.linux P f N top s.sp other) u) b b' :=
  linux_heap_signal h free al (started_less started (Nat.le_add_right ..)) (linux_rights (heap_pages h) page started above aside) hb

theorem linux_units_heap_process (h : transf_c_units_heap syms size ps check = .ok f) (linked : link_list ps = some p)
    (free : unitsMargin syms ps = some G) (page : PageSize P) (al : N % 16 = 0) (started : Elf.Started f (N + G + P) s)
    (above : s.sp.toNat ≤ top) (aside : Aside N G s.sp other)
    (hb : ProgramBehaves (running (Elf.linux P f N top s.sp other) symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧
      Cut (Elf.linux P f N top s.sp other) symbols s
        (fun u => Exhausted f N (N + G) s.sp u ∧ ¬ Allowed (Elf.linux P f N top s.sp other) u) b b' :=
  linux_units_heap_signal h linked free al (started_less started (Nat.le_add_right ..)) (linux_rights (units_heap_pages h linked) page started above aside) hb

/-- **From the compiler to the process, with no other premise.** The compiler
    wrote `f` for the C program `p`. Then `p` has a margin `G`; Linux can start
    `f` with any stack of at most `2 ^ 46` bytes; and each process that it
    starts, with `N` bytes of stack and pages of `P` bytes, does what `p` does,
    with fewer undefined behaviors, or the beginning of that up to an
    instruction that needs one of the `G` bytes below its stack. -/
theorem linux_program (h : transf_c_executable syms size p check = .ok f) :
    ∃ G, margin syms p = some G ∧ (∀ M ≤ 2 ^ 46, ∃ s, Elf.Started f M s) ∧
      ∀ (P N top : Nat) (s : MState) (other : Zones) (symbols : Senv.T) (b : ProgramBehavior),
        PageSize P → N % 16 = 0 → Elf.Started f (N + G + P) s → s.sp.toNat ≤ top → Aside N G s.sp other →
        ProgramBehaves (running (Elf.linux P f N top s.sp other) symbols s) b →
        ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧
          Cut (Elf.linux P f N top s.sp other) symbols s
            (fun u => Overflows f N (N + G) s.sp u ∧ ¬ Allowed (Elf.linux P f N top s.sp other) u) b b' :=
  let ⟨G, free⟩ := executable_margin h
  ⟨G, free, fun _ le => executable_starts h le, fun _ _ _ _ _ _ _ page al started above aside hb =>
    linux_process h free page al started above aside hb⟩

/-- **There is such a process**, for each size of pages and each stack that
    fits below `2 ^ 46`: it has a behavior, and that is one of the two cases.
    So `linux_program` is not about nothing. Here the process has no other
    mappings, and its stack ends at the first stack pointer. -/
theorem linux_program_exists (h : transf_c_executable syms size p check = .ok f) (page : PageSize P) (al : N % 16 = 0)
    (symbols : Senv.T) :
    ∃ G, margin syms p = some G ∧ (N + G + P ≤ 2 ^ 46 → ∃ s b b', Elf.Started f (N + G + P) s ∧
      ProgramBehaves (running (Elf.linux P f N s.sp.toNat s.sp .empty) symbols s) b ∧
      ProgramBehaves (ending (Csem.semantics p)) b' ∧
      Cut (Elf.linux P f N s.sp.toNat s.sp .empty) symbols s
        (fun u => Overflows f N (N + G) s.sp u ∧ ¬ Allowed (Elf.linux P f N s.sp.toNat s.sp .empty) u) b b') := by
  obtain ⟨G, free⟩ := executable_margin h
  refine ⟨G, free, fun le => ?_⟩
  obtain ⟨s, started⟩ := executable_starts h le
  obtain ⟨b, hb⟩ := state_behaves_exists (L := running (Elf.linux P f N s.sp.toNat s.sp .empty) symbols s) s
  have runs : ProgramBehaves (running (Elf.linux P f N s.sp.toNat s.sp .empty) symbols s) b :=
    .program_runs (L := running (Elf.linux P f N s.sp.toNat s.sp .empty) symbols s) s _ rfl hb
  obtain ⟨b', source, cut⟩ := linux_process h free page al started (Nat.le_refl _) Aside.empty runs
  exact ⟨s, b, b', started, runs, source, cut⟩

/-- **The same for a program that calls `malloc` and `free`**: or the process
    ends in `malloc`, when the arena is full. -/
theorem linux_heap_program (h : transf_c_heap syms size p check = .ok f) :
    ∃ G, margin syms p = some G ∧ (∀ M ≤ 2 ^ 46, ∃ s, Elf.Started f M s) ∧
      ∀ (P N top : Nat) (s : MState) (other : Zones) (symbols : Senv.T) (b : ProgramBehavior),
        PageSize P → N % 16 = 0 → Elf.Started f (N + G + P) s → s.sp.toNat ≤ top → Aside N G s.sp other →
        ProgramBehaves (running (Elf.linux P f N top s.sp other) symbols s) b →
        ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧
          Cut (Elf.linux P f N top s.sp other) symbols s
            (fun u => Exhausted f N (N + G) s.sp u ∧ ¬ Allowed (Elf.linux P f N top s.sp other) u) b b' :=
  let ⟨G, free⟩ := heap_margin h
  ⟨G, free, fun _ le => heap_starts h le, fun _ _ _ _ _ _ _ page al started above aside hb =>
    linux_heap_process h free page al started above aside hb⟩

theorem linux_heap_program_exists (h : transf_c_heap syms size p check = .ok f) (page : PageSize P) (al : N % 16 = 0)
    (symbols : Senv.T) :
    ∃ G, margin syms p = some G ∧ (N + G + P ≤ 2 ^ 46 → ∃ s b b', Elf.Started f (N + G + P) s ∧
      ProgramBehaves (running (Elf.linux P f N s.sp.toNat s.sp .empty) symbols s) b ∧
      ProgramBehaves (ending (Csem.semantics p)) b' ∧
      Cut (Elf.linux P f N s.sp.toNat s.sp .empty) symbols s
        (fun u => Exhausted f N (N + G) s.sp u ∧ ¬ Allowed (Elf.linux P f N s.sp.toNat s.sp .empty) u) b b') := by
  obtain ⟨G, free⟩ := heap_margin h
  refine ⟨G, free, fun le => ?_⟩
  obtain ⟨s, started⟩ := heap_starts h le
  obtain ⟨b, hb⟩ := state_behaves_exists (L := running (Elf.linux P f N s.sp.toNat s.sp .empty) symbols s) s
  have runs : ProgramBehaves (running (Elf.linux P f N s.sp.toNat s.sp .empty) symbols s) b :=
    .program_runs (L := running (Elf.linux P f N s.sp.toNat s.sp .empty) symbols s) s _ rfl hb
  obtain ⟨b', source, cut⟩ := linux_heap_process h free page al started (Nat.le_refl _) Aside.empty runs
  exact ⟨s, b, b', started, runs, source, cut⟩

/-- The same for units that are compiled one by one and linked: `p` is their
    link in the sense of CompCert. -/
theorem linux_units_program (h : transf_c_units syms size ps check = .ok f) (linked : link_list ps = some p) :
    ∃ G, unitsMargin syms ps = some G ∧ (∀ M ≤ 2 ^ 46, ∃ s, Elf.Started f M s) ∧
      ∀ (P N top : Nat) (s : MState) (other : Zones) (symbols : Senv.T) (b : ProgramBehavior),
        PageSize P → N % 16 = 0 → Elf.Started f (N + G + P) s → s.sp.toNat ≤ top → Aside N G s.sp other →
        ProgramBehaves (running (Elf.linux P f N top s.sp other) symbols s) b →
        ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧
          Cut (Elf.linux P f N top s.sp other) symbols s
            (fun u => Overflows f N (N + G) s.sp u ∧ ¬ Allowed (Elf.linux P f N top s.sp other) u) b b' :=
  let ⟨G, free⟩ := units_margin h linked
  ⟨G, free, fun _ le => units_starts h linked le, fun _ _ _ _ _ _ _ page al started above aside hb =>
    linux_units_process h linked free page al started above aside hb⟩

theorem linux_units_heap_program (h : transf_c_units_heap syms size ps check = .ok f) (linked : link_list ps = some p) :
    ∃ G, unitsMargin syms ps = some G ∧ (∀ M ≤ 2 ^ 46, ∃ s, Elf.Started f M s) ∧
      ∀ (P N top : Nat) (s : MState) (other : Zones) (symbols : Senv.T) (b : ProgramBehavior),
        PageSize P → N % 16 = 0 → Elf.Started f (N + G + P) s → s.sp.toNat ≤ top → Aside N G s.sp other →
        ProgramBehaves (running (Elf.linux P f N top s.sp other) symbols s) b →
        ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧
          Cut (Elf.linux P f N top s.sp other) symbols s
            (fun u => Exhausted f N (N + G) s.sp u ∧ ¬ Allowed (Elf.linux P f N top s.sp other) u) b b' :=
  let ⟨G, free⟩ := units_heap_margin h linked
  ⟨G, free, fun _ le => units_heap_starts h linked le, fun _ _ _ _ _ _ _ page al started above aside hb =>
    linux_units_heap_process h linked free page al started above aside hb⟩

omit abi [CompilerOptions] [SimplExpr.FreshIdentOracle] [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
/-- The process has at least the rights of the file with `N` bytes of stack,
    whatever else is mapped. -/
theorem linux_le (ok : Elf.checkPages f = true) (page : PageSize P) (started : Elf.Started f (N + P) s) (above : s.sp.toNat ≤ top) :
    (Elf.zones f N s.sp).Le (Elf.linux P f N top s.sp other) :=
  have le := (pages_rights (G := 0) ok page started above).le
  ⟨fun x h => .inl (le.readable x h), fun x h => .inl (le.writable x h), fun x h => .inl (le.executable x h)⟩

omit abi [CompilerOptions] [SimplExpr.FreshIdentOracle] [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
/-- A process with `M` bytes of stack has the rights of the file with fewer
    bytes of stack. -/
theorem linux_wide {M : Nat} (ok : Elf.checkPages f = true) (page : PageSize P) (le : N ≤ M) (started : Elf.Started f (M + P) s)
    (above : s.sp.toNat ≤ top) : (Elf.zones f N s.sp).Le (Elf.linux P f M top s.sp other) :=
  have big := linux_le (other := other) ok page started above
  have small := zones_wide (f := f) (sp := s.sp) le
  ⟨fun x h => big.readable x (small.readable x h), fun x h => big.writable x (small.writable x h),
    fun x h => big.executable x (small.executable x h)⟩

variable {M : Nat}

/-- **A program with a static bound for its stack**, in a process that has
    at least the `N` bytes which the compiler computed (Linux gives 8 MiB if
    nobody asks for less): all that the process does is a behavior of the C
    program, with fewer undefined behaviors. There is no early end. -/
theorem linux_bounded (h : transf_c_executable syms N p true = .ok f) (page : PageSize P) (le : N ≤ M)
    (started : Elf.Started f (M + P) s) (above : s.sp.toNat ≤ top)
    (hb : ProgramBehaves (running (Elf.linux P f M top s.sp other) symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧ behavior_improves b' b :=
  linux_correct h (fun no => by cases no) (started_less started (Nat.le_add_right_of_le le))
    (linux_wide (executable_pages h) page le started above) hb

/-- And exactly one of its behaviors, if the program has no undefined
    behavior. -/
theorem linux_bounded_defined (h : transf_c_executable syms N p true = .ok f) (page : PageSize P) (le : N ≤ M)
    (started : Elf.Started f (M + P) s) (above : s.sp.toNat ≤ top) (safe : Complements.Satisfies (Csem.semantics p) not_wrong)
    (hb : ProgramBehaves (running (Elf.linux P f M top s.sp other) symbols s) b) : ProgramBehaves (ending (Csem.semantics p)) b :=
  linux_defined h (fun no => by cases no) (started_less started (Nat.le_add_right_of_le le))
    (linux_wide (executable_pages h) page le started above) safe hb

/-- The same for a program of several files. -/
theorem linux_units_bounded (h : transf_c_units syms N ps true = .ok f) (linked : link_list ps = some p) (page : PageSize P)
    (le : N ≤ M) (started : Elf.Started f (M + P) s) (above : s.sp.toNat ≤ top)
    (hb : ProgramBehaves (running (Elf.linux P f M top s.sp other) symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧ behavior_improves b' b := by
  obtain ⟨b₁, h₁, -, lift⟩ := Cut.more_rights (Bad := fun _ => False)
    (linux_wide (other := other) (top := top) (units_pages h linked) page le started above) (fun _ h => h.elim) hb
  obtain ⟨symbols', refines⟩ := units_refines h linked (fun no => by cases no) (started_less started (Nat.le_add_right_of_le le))
  obtain ⟨b', source, improves⟩ := refines.preservation b₁ (running_symbols h₁)
  exact ⟨b', source, (lift (.inl improves)).elim id fun ⟨_, _, _, _, _, no, _⟩ => no.elim⟩

omit abi [CompilerOptions] [SimplExpr.FreshIdentOracle] [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle] in
/-- When `malloc` has no memory, its store through the null pointer is an
    access that the process may not make, whatever else is mapped, if nothing
    is mapped at address 0. -/
theorem linux_full {small : Zones} (ok : Elf.checkPages f = true) (page : PageSize P) (started : Elf.Started f (M + P) s)
    (above : s.sp.toNat ≤ top) (null : ¬ other.writable 0) (full : HeapFull small u) : HeapFull (Elf.linux P f M top s.sp other) u := by
  refine ⟨fun allowed => ?_, full.next, full.null⟩
  have := allowed.safe _ full.next ⟨true, u.x 4 + 0, 8⟩ List.mem_cons_self 0 (show 0 < 8 by decide)
  rw [full.null] at this
  exact this.elim (pages_rights (G := 0) ok page started above).null null

/-- **A program with `malloc` and a static bound for its stack**, in a
    process that has at least the `N` bytes which the compiler computed and
    nothing mapped at address 0: all that the process does is a behavior of
    the C program, with fewer undefined behaviors, or the beginning of one up
    to a call of `malloc` for which the arena has no room. There the next
    instruction is the store of `malloc` through the null pointer, and the
    process may not execute it. The stack does not overflow. -/
theorem linux_heap_bounded (h : transf_c_heap syms N p true = .ok f) (page : PageSize P) (le : N ≤ M)
    (started : Elf.Started f (M + P) s) (above : s.sp.toNat ≤ top) (null : ¬ other.writable 0)
    (hb : ProgramBehaves (running (Elf.linux P f M top s.sp other) symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧
      Cut (Elf.linux P f M top s.sp other) symbols s (HeapFull (Elf.linux P f M top s.sp other)) b b' := by
  have full := fun u => linux_full (u := u) (small := Elf.zones f N s.sp) (heap_pages h) page started above null
  obtain ⟨b₁, h₁, -, lift⟩ := Cut.more_rights (Bad := HeapFull (Elf.zones f N s.sp))
    (linux_wide (other := other) (top := top) (heap_pages h) page le started above) (fun u bad => .access (full u bad).fault) hb
  obtain ⟨b', source, cut⟩ := executable_heap h (fun no => by cases no) (started_less started (Nat.le_add_right_of_le le)) symbols h₁
  exact ⟨b', source, (lift cut).imp fun u bad => full u bad.1⟩

/-- The same for a program of several files. -/
theorem linux_units_heap_bounded (h : transf_c_units_heap syms N ps true = .ok f) (linked : link_list ps = some p) (page : PageSize P)
    (le : N ≤ M) (started : Elf.Started f (M + P) s) (above : s.sp.toNat ≤ top) (null : ¬ other.writable 0)
    (hb : ProgramBehaves (running (Elf.linux P f M top s.sp other) symbols s) b) :
    ∃ b', ProgramBehaves (ending (Csem.semantics p)) b' ∧
      Cut (Elf.linux P f M top s.sp other) symbols s (HeapFull (Elf.linux P f M top s.sp other)) b b' := by
  have full := fun u => linux_full (u := u) (small := Elf.zones f N s.sp) (units_heap_pages h linked) page started above null
  obtain ⟨b₁, h₁, -, lift⟩ := Cut.more_rights (Bad := HeapFull (Elf.zones f N s.sp))
    (linux_wide (other := other) (top := top) (units_heap_pages h linked) page le started above) (fun u bad => .access (full u bad).fault) hb
  obtain ⟨b', source, cut⟩ := units_heap h linked (fun no => by cases no) (started_less started (Nat.le_add_right_of_le le)) symbols h₁
  exact ⟨b', source, (lift cut).imp fun u bad => full u bad.1⟩

/-- **There is such a process**, for each stack of at least the bound that
    fits below `2 ^ 46` with one page: it has a behavior, and that is a
    behavior of the C program, up to undefined behavior. -/
theorem linux_bounded_exists (h : transf_c_executable syms N p true = .ok f) (page : PageSize P) (le : N ≤ M)
    (fits : M + P ≤ 2 ^ 46) (symbols : Senv.T) :
    ∃ s b b', Elf.Started f (M + P) s ∧ ProgramBehaves (running (Elf.linux P f M s.sp.toNat s.sp .empty) symbols s) b ∧
      ProgramBehaves (ending (Csem.semantics p)) b' ∧ behavior_improves b' b := by
  obtain ⟨s, started⟩ := executable_starts h fits
  obtain ⟨b, hb⟩ := state_behaves_exists (L := running (Elf.linux P f M s.sp.toNat s.sp .empty) symbols s) s
  have runs : ProgramBehaves (running (Elf.linux P f M s.sp.toNat s.sp .empty) symbols s) b :=
    .program_runs (L := running (Elf.linux P f M s.sp.toNat s.sp .empty) symbols s) s _ rfl hb
  obtain ⟨b', source, improves⟩ := linux_bounded h page le started (Nat.le_refl _) runs
  exact ⟨s, b, b', started, runs, source, improves⟩

/-- The same with `malloc`. -/
theorem linux_heap_bounded_exists (h : transf_c_heap syms N p true = .ok f) (page : PageSize P) (le : N ≤ M)
    (fits : M + P ≤ 2 ^ 46) (symbols : Senv.T) :
    ∃ s b b', Elf.Started f (M + P) s ∧ ProgramBehaves (running (Elf.linux P f M s.sp.toNat s.sp .empty) symbols s) b ∧
      ProgramBehaves (ending (Csem.semantics p)) b' ∧
      Cut (Elf.linux P f M s.sp.toNat s.sp .empty) symbols s (HeapFull (Elf.linux P f M s.sp.toNat s.sp .empty)) b b' := by
  obtain ⟨s, started⟩ := heap_starts h fits
  obtain ⟨b, hb⟩ := state_behaves_exists (L := running (Elf.linux P f M s.sp.toNat s.sp .empty) symbols s) s
  have runs : ProgramBehaves (running (Elf.linux P f M s.sp.toNat s.sp .empty) symbols s) b :=
    .program_runs (L := running (Elf.linux P f M s.sp.toNat s.sp .empty) symbols s) s _ rfl hb
  obtain ⟨b', source, cut⟩ := linux_heap_bounded h page le started (Nat.le_refl _) id runs
  exact ⟨s, b, b', started, runs, source, cut⟩

/-- **At any time**, what the process has done is the beginning of what the
    program does, if the program has no undefined behavior: also for programs
    that never end, and for each size of the stack. -/
theorem linux_process_run (h : transf_c_executable syms size p check = .ok f) (free : margin syms p = some G)
    (page : PageSize P) (al : N % 16 = 0) (started : Elf.Started f (N + G + P) s) (above : s.sp.toNat ≤ top)
    (aside : Aside N G s.sp other) (safe : Complements.Satisfies (Csem.semantics p) not_wrong)
    (run : (running (Elf.linux P f N top s.sp other) symbols s).Star s t u) :
    ∃ b, ProgramBehaves (ending (Csem.semantics p)) b ∧ behavior_prefix t b :=
  run_begins safe (linux_process h free page al started above aside) run

/-- The same with a heap. -/
theorem linux_heap_process_run (h : transf_c_heap syms size p check = .ok f) (free : margin syms p = some G)
    (page : PageSize P) (al : N % 16 = 0) (started : Elf.Started f (N + G + P) s) (above : s.sp.toNat ≤ top)
    (aside : Aside N G s.sp other) (safe : Complements.Satisfies (Csem.semantics p) not_wrong)
    (run : (running (Elf.linux P f N top s.sp other) symbols s).Star s t u) :
    ∃ b, ProgramBehaves (ending (Csem.semantics p)) b ∧ behavior_prefix t b :=
  run_begins safe (linux_heap_process h free page al started above aside) run

/-- The same for programs of several files. -/
theorem linux_units_process_run (h : transf_c_units syms size ps check = .ok f) (linked : link_list ps = some p)
    (free : unitsMargin syms ps = some G) (page : PageSize P) (al : N % 16 = 0) (started : Elf.Started f (N + G + P) s)
    (above : s.sp.toNat ≤ top) (aside : Aside N G s.sp other) (safe : Complements.Satisfies (Csem.semantics p) not_wrong)
    (run : (running (Elf.linux P f N top s.sp other) symbols s).Star s t u) :
    ∃ b, ProgramBehaves (ending (Csem.semantics p)) b ∧ behavior_prefix t b :=
  run_begins safe (linux_units_process h linked free page al started above aside) run

theorem linux_units_heap_process_run (h : transf_c_units_heap syms size ps check = .ok f) (linked : link_list ps = some p)
    (free : unitsMargin syms ps = some G) (page : PageSize P) (al : N % 16 = 0) (started : Elf.Started f (N + G + P) s)
    (above : s.sp.toNat ≤ top) (aside : Aside N G s.sp other) (safe : Complements.Satisfies (Csem.semantics p) not_wrong)
    (run : (running (Elf.linux P f N top s.sp other) symbols s).Star s t u) :
    ∃ b, ProgramBehaves (ending (Csem.semantics p)) b ∧ behavior_prefix t b :=
  run_begins safe (linux_units_heap_process h linked free page al started above aside) run

/-- With a static bound for the stack and `malloc`: if the program has no
    undefined behavior, the process does what the program does, or the
    beginning of it until the arena is full. -/
theorem linux_heap_bounded_defined (h : transf_c_heap syms N p true = .ok f) (page : PageSize P) (le : N ≤ M)
    (started : Elf.Started f (M + P) s) (above : s.sp.toNat ≤ top) (null : ¬ other.writable 0)
    (safe : Complements.Satisfies (Csem.semantics p) not_wrong)
    (hb : ProgramBehaves (running (Elf.linux P f M top s.sp other) symbols s) b) :
    ProgramBehaves (ending (Csem.semantics p)) b ∨ ∃ b' t u, ProgramBehaves (ending (Csem.semantics p)) b' ∧ behavior_prefix t b' ∧
      b = .GoesWrong t ∧ (running (Elf.linux P f M top s.sp other) symbols s).Star s t u ∧
      HeapFull (Elf.linux P f M top s.sp other) u := by
  obtain ⟨b', source, (rfl | ⟨t, rfl, -⟩) | ⟨t, u, e, begins, run, full⟩⟩ := linux_heap_bounded h page le started above null hb
  · exact .inl source
  · exact (csem_safe safe _ source).elim
  · exact .inr ⟨b', t, u, source, begins, e, run, full⟩

end LCC.AArch64.Executable
