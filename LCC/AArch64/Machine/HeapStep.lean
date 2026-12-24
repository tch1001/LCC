/-
  The program with `malloc` and `free` on the machine.

  In the semantics of CompCert, `malloc` always succeeds. Here it does so as
  long as the arena has room. `request` is the number of bytes that the next
  step takes from it, and `heap_simulation` shows that the machine follows
  each step for which there is room. If there is none, the machine comes to
  an instruction that faults (`heap_full`).
-/
import LCC.AArch64.Machine.Heap
import LCC.AArch64.Machine.Blocks
import LCC.AArch64.Machine.Restrict

namespace LCC.AArch64.Machine
open Asm Smallstep SystemCalls
open Expanded (memory)

attribute [local instance] externalCalls

variable {z : Zones} {A : Place} {rs rs' : Regset} {m m₁ m' : Mem} {used : Nat} {ge : Genv} {s s' : MState} {r : Loading}
  {abi : Archi.AbiKind} {st st' : State} {t : Trace} {b : Block}

/-- The bytes that the next step takes from the arena. -/
def request (ge : Genv) : State → Nat
  | .State rs _ => match rs .PC, rs (.IR .X0) with
    | .Vptr b _, .Vlong n => match LCC.Genv.find_funct_ptr ge b with
      | some (.External .EF_malloc) => taken n.toNat
      | _ => 0
    | _, _ => 0

theorem request_internal {o : Ptrofs} {f : Function} (pc : rs .PC = .Vptr b o) (hf : LCC.Genv.find_funct_ptr ge b = some (.Internal f)) :
    request ge (.State rs m) = 0 := by
  simp only [request, pc]
  split
  · rename_i h _
    cases h
    rw [hf]
  · rfl

theorem request_external {o : Ptrofs} {ef : ExternalFunction} (pc : rs .PC = .Vptr b o)
    (hf : LCC.Genv.find_funct_ptr ge b = some (.External ef)) (ne : ef ≠ .EF_malloc) : request ge (.State rs m) = 0 := by
  simp only [request, pc]
  split
  · rename_i h _
    cases h
    rw [hf]
    split
    · rename_i h
      cases h
      contradiction
    · rfl
  · rfl

theorem request_malloc {o : Ptrofs} {n : Int64} (pc : rs .PC = .Vptr b o) (hf : LCC.Genv.find_funct_ptr ge b = some (.External .EF_malloc))
    (x : rs (.IR .X0) = .Vlong n) : request ge (.State rs m) = taken n.toNat := by
  simp only [request, pc, x, hf]

/-- The state `s` of the machine corresponds to `st`, and `used` bytes of the
    arena are in use. The blocks of `K` have their addresses since the start. -/
structure HeapMatches (z : Zones) (r : Loading) (ge : Genv) (K : Place) (st : State) (s : MState) (used : Nat) : Prop where
  matched : ∃ A : Place, Extends K A ∧ Matches (· = A) (z.withHeap used) r.image (closed r) ge st s ∧ ∀ b a, A b = some a → Mem.valid_block (memory st) b
  cell : (cellOf s.mem).toNat = used
  small : used < 2 ^ 30
  even : used % 16 = 0

/-- The program itself has no steps in the library. -/
theorem closed_plus (clear : Clear z) (small : used + 16 ≤ heapSize) (h : Plus (Step (z.withHeap used)) (closed r) s t s') :
    t = E0 ∧ Crosses z.withArena s E0 s' ∧ cellOf s'.mem = cellOf s.mem := by
  have quiet : ∀ {s t s'}, Step (z.withHeap used) (closed r) s t s' → t = E0 := by
    intro s t s' h
    cases h with
    | instruction => rfl
    | library _ h => exact h.elim
  have one : ∀ {s t s'}, Step (z.withHeap used) (closed r) s t s' → ProcessStep (z.withHeap used) s t s' := by
    intro s t s' h
    cases h with
    | instruction _ allowed h => exact .instruction allowed h
    | library _ h => exact h.elim
  have star : ∀ {s t s'}, Star (Step (z.withHeap used)) (closed r) s t s' →
      t = E0 ∧ Star (fun _ : Unit => ProcessStep z.withArena) () s E0 s' ∧ cellOf s'.mem = cellOf s.mem := by
    intro s t s' h
    induction h with
    | refl => exact ⟨rfl, .refl _, rfl⟩
    | step h _ e ih =>
      cases quiet h
      cases ih.1
      exact ⟨e, .step ((one h).mono (withHeap_arena small)) ih.2.1 rfl, ih.2.2.trans (cellOf_congr fun k hk => (one h).fixed (cell_fixed clear hk))⟩
  cases h with
  | left h rest e =>
    cases quiet h
    cases (star rest).1
    exact ⟨e, .silent (.left ((one h).mono (withHeap_arena small)) (star rest).2.1 rfl),
      (star rest).2.2.trans (cellOf_congr fun k hk => (one h).fixed (cell_fixed clear hk))⟩

/-! ## Calls -/

theorem ptrofs_long (n : Ptrofs) : Vptrofs n = .Vlong n := by
  change Val.Vlong (I64.repr (I64.unsigned n)) = _
  rw [I64.repr_unsigned]

theorem first_argument {sg : Signature} {v : Val} (loc : loc_arguments abi sg = [.One (.R .R0)])
    (h : extcall_arguments abi rs m sg [v]) : v = rs (.IR .X0) := by
  unfold extcall_arguments Mach.extcall_arguments at h
  rw [loc] at h
  have := register_arguments (regs := [.R0]) h
  exact (List.cons.inj this).1

/-- The state after a call. -/
theorem after_call {A' : Place} {zones' : Zones} {img : Image} {lib : Library} {sg : Signature} {v : Val}
    (regs : Regs A rs s) (stack : ∀ b o a, rs .SP = .Vptr b o → A b = some a → a.toNat % 16 = 0) (sub : Extends A A')
    (world : World A' zones' img lib.entry ge s'.mem) (next : s'.pc = s.x 30)
    (st' : Start A' zones' (set_pair (loc_external_result sg) v (undef_caller_save_regs rs)) m' s')
    (hrs : rs' = set (set_pair (loc_external_result sg) v (undef_caller_save_regs rs)) .PC (Expanded.enter ge (rs (.IR .X30)))) :
    Matches (· = A') zones' img lib ge (.State rs' m') s' := by
  refine .intro ⟨?_, st'.mem, st'.layout⟩ world ?_ ?_ rfl
  · rw [hrs]; exact st'.regs.setPC _
  · exact world.enter ((regs.x .X30).mono sub) (by rw [hrs]; simp [Asm.set]) next
  · intro b' o' a' h' ha'
    rw [hrs] at h'
    have h' : rs .SP = .Vptr b' o' := by
      rw [← h', ← external_stack sg v rs]; simp [Asm.set]
    obtain ⟨a, ha, -⟩ := (show Rep A (.Vptr b' o') s.sp from h' ▸ regs.sp)
    cases (sub _ _ ha).symm.trans ha'
    exact stack b' o' _ h' ha

/-- All functions that the program declares have code. -/
def onlyHeap (p : Asm.Program) : Bool :=
  (externals (LCC.Genv.globalenv p)).all fun (_, ef) => heapStub ef != []

variable {p : Asm.Program} {K : Place}

theorem heap_simulation (clear : Clear z) (hr : r.image.stub = heapStub) (only : onlyHeap p = true)
    (step : Expanded.Step abi r.image.relocation (LCC.Genv.globalenv p) st t st')
    (h : HeapMatches z r (LCC.Genv.globalenv p) K st s used) (fits : used + request (LCC.Genv.globalenv p) st < 2 ^ 30) :
    (∃ s', Crosses z.withArena s t s' ∧
        HeapMatches z r (LCC.Genv.globalenv p) K st' s' (used + request (LCC.Genv.globalenv p) st)) ∨
      (distance st' < distance st ∧ t = E0 ∧ HeapMatches z r (LCC.Genv.globalenv p) K st' s (used + request (LCC.Genv.globalenv p) st)) := by
  obtain ⟨⟨A, kept₀, matched, known⟩, cell, small, even⟩ := h
  have size : used + 16 ≤ heapSize := by have := heap_size; omega
  have known' : ∀ b a, A b = some a → Mem.valid_block (memory st') b := fun b a h => Expanded.step_valid step (known b a h)
  -- the program's own steps
  have inside : request (LCC.Genv.globalenv p) st = 0 →
      ((∃ s', Plus (Step (z.withHeap used)) (closed r) s t s' ∧ Matches (· = A) (z.withHeap used) r.image (closed r) (LCC.Genv.globalenv p) st' s') ∨
        (distance st' < distance st ∧ t = E0 ∧ Matches (· = A) (z.withHeap used) r.image (closed r) (LCC.Genv.globalenv p) st' s)) →
      (∃ s', Crosses z.withArena s t s' ∧
          HeapMatches z r (LCC.Genv.globalenv p) K st' s' (used + request (LCC.Genv.globalenv p) st)) ∨
        (distance st' < distance st ∧ t = E0 ∧ HeapMatches z r (LCC.Genv.globalenv p) K st' s (used + request (LCC.Genv.globalenv p) st)) := by
    intro none h
    rw [none, Nat.add_zero]
    rcases h with ⟨s', plus, m⟩ | ⟨less, e, m⟩
    · obtain ⟨rfl, moves, same⟩ := closed_plus clear size plus
      exact .inl ⟨s', moves, ⟨A, kept₀, m, known'⟩, by rw [same]; exact cell, small, even⟩
    · exact .inr ⟨less, e, ⟨A, kept₀, m, known'⟩, cell, small, even⟩
  cases step with
  | internal b ofs f i rs m rs' m' hpc hfun hinstr haligned hexec =>
    refine inside (request_internal hpc hfun) ?_
    rcases internal_simulation matched hpc hfun hinstr haligned hexec with r | ⟨d, r⟩
    · exact .inl r
    · exact .inr ⟨d, rfl, r⟩
  | builtin b ofs f ef args res rs m vargs t vres rs' m' lbl body hpc hfun hinstr hkept hbody hcode haligned hargs hext hrs =>
    exact inside (request_internal hpc hfun)
      (builtin_simulation (extra_faithful p) rfl matched hpc hfun hinstr hkept hbody hcode haligned hargs hext hrs)
  | external b ef args result rs m m₁ t rs' m' hpc hfun haligned hargs hstack hext hrs =>
    refine .inl ?_
    cases matched with
    | @intro A' _ _ _ st world pc stack kept =>
      cases kept
      have here := pc.external b ef hpc hfun
      obtain ⟨a, ha, entry, code⟩ := world.external b ef hfun
      cases here.symm.trans ha
      rw [hr] at code
      have ok := List.all_eq_true.mp only _ (mem_externals hfun)
      simp only [bne_iff_ne, ne_eq] at ok
      by_cases malloc : ef = .EF_malloc
      · -- a new block
        subst malloc
        have hext : ExtcallMallocSem _ args m₁ t result m' := hext
        cases hext with
        | intro sz _ m₂ b' _ alloc header =>
          have x₀ : rs (.IR .X0) = .Vlong sz :=
            (first_argument (by cases abi <;> rfl) hargs).symm.trans (ptrofs_long sz)
          have arg : s.x 0 = sz := (show Rep _ (.Vlong sz) _ from x₀ ▸ st.regs.x .X0)
          rw [request_malloc hpc hfun x₀] at fits ⊢
          have test := grown_ok (used := cellOf s.mem) (n := s.x 0) (by omega)
          rw [cell, arg, if_pos fits] at test
          obtain ⟨s', steps, same, next, mem, x⟩ := malloc_done (code.arena clear) (fun k hk => cell_own k hk) (by rw [arg]; exact test.1)
          rw [arg] at mem
          obtain ⟨rel, lay, -⟩ := st.mem.yield (n := 0) st.layout st.regs.sp hstack (by decide) fun _ _ => rfl
          have more := le_taken sz.toNat
          have even' := taken_mod sz.toNat
          have big := heap_size
          have base := heap_base
          have place : (arena + cellOf s.mem + 16).toNat = heapBase + 16 + used := by
            rw [BitVec.toNat_add, BitVec.toNat_add, arena_toNat, cell]
            rw [show (16 : BitVec 64).toNat = 16 from rfl]
            omega
          obtain ⟨sub, rel', lay', valid⟩ := malloc_memory (w := grown (cellOf s.mem) sz) clear rel lay
            (fun b a h => by rw [Mem.valid_block, Expanded.yield_next hstack]; exact known b a h) (by omega) even alloc header place
          have world' := (world.grow clear (Nat.le_add_right used (taken sz.toNat)) (by omega) (grown (cellOf s.mem) sz)).mono sub
          rw [← mem] at rel' world'
          refine ⟨s', .silent steps.plus, ⟨_, fun b a h => sub b a (kept₀ b a h), after_call st.regs stack sub world' next
            ⟨(st.regs.mono sub).answered same.kept rfl (v := .Vptr b' POfs.zero) ⟨arena + cellOf s.mem + 16, if_pos rfl, ?_⟩, rel', lay'⟩ hrs, valid⟩, ?_, fits, by omega⟩
          · rw [x]
            exact (BitVec.add_zero _).symm
          · rw [mem, cellOf_write]
            exact test.2
      · rw [request_external hpc hfun malloc, Nat.add_zero]
        by_cases free : ef = .EF_free
        · subst free
          have hext : ExtcallFreeSem _ args m₁ t result m' := hext
          obtain ⟨rel, lay, -⟩ := st.mem.yield (n := 0) st.layout st.regs.sp hstack (by decide) fun _ _ => rfl
          have steps := free_done (code.arena clear)
          have fin : t = E0 ∧ result = .Vundef ∧ MemRel A m' s.mem ∧ Layout A (z.withHeap used) m' := by
            cases hext with
            | ptr _ _ _ _ _ _ gone => exact ⟨rfl, rfl, free_memory rel lay gone⟩
            | null => exact ⟨rfl, rfl, rel, lay⟩
          obtain ⟨rfl, rfl, rel', lay'⟩ := fin
          exact ⟨_, .silent steps.plus, ⟨A, kept₀, after_call (s' := { s with pc := s.x 30 }) st.regs stack (fun _ _ h => h) world rfl
            ⟨st.regs.returned (v := .Vundef) ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, rfl⟩ (.inr rfl) trivial, rel', lay'⟩ hrs, known'⟩, cell, small, even⟩
        · have eq : heapStub ef = stub ef := by
            cases ef <;> first | exact absurd rfl malloc | exact absurd rfl free | rfl
          rw [eq] at ok code
          obtain ⟨s', steps, one, next, keep, st'⟩ := stub_call ok st code hargs hstack hext
          have steps := steps.mono (withHeap_arena size)
          have moves : Crosses z.withArena s t s' := by
            refine ⟨?_, fun part => stub_restrict ok part one steps (code.arena clear)⟩
            match hl : stub ef, ok, steps with
            | _ :: l, _, h => exact h.plus
          exact ⟨s', moves, ⟨A, kept₀, after_call st.regs stack (fun _ _ h => h) (world.congr keep) next st' hrs, known'⟩,
            by rw [cellOf_congr fun k hk => keep _ (cell_fixed clear hk)]; exact cell, small, even⟩

/-- A request for which there is no room. -/
theorem heap_full (clear : Clear z) (hr : r.image.stub = heapStub) (null : ¬ z.writable 0)
    (h : HeapMatches z r (LCC.Genv.globalenv p) K st s used) (step : Expanded.Step abi r.image.relocation (LCC.Genv.globalenv p) st t st')
    (over : 2 ^ 30 ≤ used + request (LCC.Genv.globalenv p) st) :
    t = E0 ∧ ∃ u, Steps z.withArena 9 s E0 u ∧ HeapFull z.withArena u := by
  obtain ⟨⟨A, kept₀, matched, known⟩, cell, small, even⟩ := h
  cases step with
  | internal _ _ _ _ _ _ _ _ hpc hfun => rw [request_internal hpc hfun] at over; omega
  | builtin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpc hfun => rw [request_internal hpc hfun] at over; omega
  | external b ef args result rs m m₁ t rs' m' hpc hfun haligned hargs hstack hext hrs =>
    by_cases malloc : ef = .EF_malloc
    · subst malloc
      cases matched with
      | @intro A' _ _ _ st world pc stack kept =>
        have here := pc.external b _ hpc hfun
        obtain ⟨a, ha, entry, code⟩ := world.external b _ hfun
        cases here.symm.trans ha
        rw [hr] at code
        have hext : ExtcallMallocSem _ args m₁ t result m' := hext
        cases hext with
        | intro sz _ m₂ b' _ alloc header =>
          have x₀ : rs (.IR .X0) = .Vlong sz :=
            (first_argument (by cases abi <;> rfl) hargs).symm.trans (ptrofs_long sz)
          have arg : s.x 0 = sz := (show Rep _ (.Vlong sz) _ from x₀ ▸ st.regs.x .X0)
          rw [request_malloc hpc hfun x₀] at over
          have test := grown_ok (used := cellOf s.mem) (n := s.x 0) (by omega)
          rw [cell, arg, if_neg (by omega)] at test
          refine ⟨rfl, malloc_full (code.arena clear) (fun k hk => (cell_own k hk).1) ?_ (by rw [arg]; exact test)⟩
          rintro (h | ⟨h, -⟩)
          · exact null h
          · have := heap_base
            simp at h
            omega
    · rw [request_external hpc hfun malloc] at over
      omega

end LCC.AArch64.Machine
