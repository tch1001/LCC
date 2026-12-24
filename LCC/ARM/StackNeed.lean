/- A static bound on the stack of a Mach program without recursion.

   Each function gets a number of bytes that covers its frame and every
   chain of calls below it. A call through a register can reach every
   function with the signature of the call. The numbers come from an
   iteration that is not trusted. The check accepts them if each function
   needs at least its frame and what each of its callees needs. -/
import LCC.ARM.OneStack

namespace LCC.ARM.StackNeed
open Mach OneStack

abbrev Needs := Block → Int

def functions (ge : genv) : List (Block × Mach.Fundef) :=
  (PTree.elements ge.defs).filterMap fun (b,g) =>
    match g with
    | .Gfun fd => some (b,fd)
    | .Gvar _ => none

/-- The functions that a call can reach. -/
def callees (ge : genv) (fs : List (Block × Mach.Fundef)) (sg : Signature) : Sum Mreg Ident → List Block
  | .inr id => (Genv.symbols ge id).toList
  | .inl _ => (fs.filter fun x => funsig x.2 = sg).map (·.1)

/-- Bytes below the frame pointer of the caller, for each callee. -/
def calls (ge : genv) (fs : List (Block × Mach.Fundef)) (f : Function) : List (Int × Block) :=
  f.fn_code.flatMap fun
    | .Mcall sg ros => (callees ge fs sg ros).map fun b => (f.fn_stacksize,b)
    | .Mtailcall sg ros => (callees ge fs sg ros).map fun b => (0,b)
    | _ => []

def covers (ge : genv) (fs : List (Block × Mach.Fundef)) (need : Needs) (b : Block) : Mach.Fundef → Bool
  | .External _ => decide (0 ≤ need b)
  | .Internal f => decide (0 ≤ need b) && decide (f.fn_stacksize ≤ need b) &&
      (calls ge fs f).all fun c => decide (c.1 + need c.2 ≤ need b)

def check (ge : genv) (need : Needs) : Bool :=
  let fs := functions ge
  fs.all fun x => covers ge fs need x.1 x.2

/-! ## Search for the numbers -/

def round (edges : List (Block × Int × List (Int × Block))) (t : PTree.t Int) : PTree.t Int :=
  edges.foldl (fun t (b,own,cs) =>
    PTree.set b (cs.foldl (fun n (k,c) => max n (k + (PTree.get c t).getD 0)) own) t) t

def search (edges : List (Block × Int × List (Int × Block))) : Nat → PTree.t Int → PTree.t Int
  | 0, t => t
  | n+1, t =>
      let t' := round edges t
      if edges.all fun e => PTree.get e.1 t' == PTree.get e.1 t then t else search edges n t'

def needs (ge : genv) : Needs :=
  let fs := functions ge
  let edges := fs.filterMap fun (b,fd) =>
    match fd with
    | .Internal f => some (b,f.fn_stacksize,(calls ge fs f).eraseDups)
    | .External _ => none
  let t := search edges (fs.length+1) (PTree.empty _)
  fun b => (PTree.get b t).getD 0

/-- Bytes of stack that suffice for the program, if the check succeeds. -/
def bound (p : Mach.Program) : Option Int :=
  let ge := Genv.globalenv p
  let need := needs ge
  if check ge need then (Genv.symbols ge p.prog_main).map need else none

/-! ## Correctness -/

variable [Caller] {cfg : Config} {ext : ExternalCall} {ra : Function → Code → Ptrofs → Prop} {p : Mach.Program}
  {ge : genv} {need : Needs} {size : Int}

theorem mem_functions {b : Block} {fd : Mach.Fundef} (h : Genv.find_funct_ptr ge b = some fd) :
    (b,fd) ∈ functions ge := by
  unfold Genv.find_funct_ptr at h
  split at h <;> try contradiction
  next e =>
  cases h
  exact List.mem_filterMap.mpr ⟨_,PTree.elements_correct _ _ _ e,rfl⟩

theorem covered (ok : check ge need = true) {b : Block} {fd : Mach.Fundef} (h : Genv.find_funct_ptr ge b = some fd) :
    covers ge (functions ge) need b fd = true :=
  List.all_eq_true.mp ok _ (mem_functions h)

theorem nonneg (ok : check ge need = true) {b : Block} {fd : Mach.Fundef} (h : Genv.find_funct_ptr ge b = some fd) :
    0 ≤ need b := by
  have := covered ok h
  cases fd <;> simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at this
  · exact this.1.1
  · exact this

theorem reaches {ros : Sum Mreg Ident} {rs : regset} {sg : Signature} {b : Block} {fd : Mach.Fundef}
    (h : find_function_ptr ge ros rs = some b) (hf : Genv.find_funct_ptr ge b = some fd) (sig : funsig fd = sg) :
    b ∈ callees ge (functions ge) sg ros := by
  cases ros with
  | inr id => exact Option.mem_toList.mpr h
  | inl r => exact List.mem_map.mpr ⟨(b,fd),List.mem_filter.mpr ⟨mem_functions hf,decide_eq_true sig⟩,rfl⟩

/-- Every suspended function has room for its need. -/
def Fine (ge : genv) (need : Needs) (size : Int) : List Stackframe → Prop
  | [] => True
  | .Stackframe fb _ _ c :: cs => (∃ f, Genv.find_funct_ptr ge fb = some (.Internal f) ∧ c <:+ f.fn_code) ∧
      used ge cs + need fb ≤ size ∧ Fine ge need size cs

def Inv (ge : genv) (need : Needs) (size : Int) : State → Prop
  | .State cs fb _ c _ _ => Fine ge need size (.Stackframe fb .Vundef .Vundef c :: cs)
  | .Callstate cs fb _ _ => Fine ge need size cs ∧
      (used ge cs ≤ size ∧ ∀ fd, Genv.find_funct_ptr ge fb = some fd → used ge cs + need fb ≤ size)
  | .Returnstate cs _ _ => Fine ge need size cs ∧ used ge cs ≤ size

theorem frame_need (ok : check ge need = true) {fb : Block} {f : Function}
    (h : Genv.find_funct_ptr ge fb = some (.Internal f)) : frameSize ge fb ≤ need fb := by
  have := covered ok h
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at this
  simp only [frameSize,h]
  exact this.1.2

theorem Fine.used (ok : check ge need = true) (nn : 0 ≤ size) : ∀ {cs}, Fine ge need size cs → OneStack.used ge cs ≤ size
  | [], _ => nn
  | .Stackframe _ _ _ _ :: _, ⟨⟨_,h,_⟩,le,_⟩ => by
    have := frame_need ok h
    simp only [OneStack.used]
    omega

theorem Inv.depth (ok : check ge need = true) {s : State} (h : Inv ge need size s) : depth ge s ≤ size := by
  cases s with
  | State cs fb sp c rs m =>
    obtain ⟨⟨f,hf,_⟩,le,_⟩ := h
    have := frame_need ok hf
    simp only [OneStack.depth]
    omega
  | Callstate => exact h.2.1
  | Returnstate => exact h.2

theorem Inv.step (ok : check (Genv.globalenv p) need = true) (nn : 0 ≤ size) {s s' : State} {t : Trace}
    (st : @Step (host cfg p) cfg ext ra (Genv.globalenv p) s t s') (h : Inv (Genv.globalenv p) need size s) :
    Inv (Genv.globalenv p) need size s' := by
  have next : ∀ {cs fb sp i c rs m sp' rs' m'}, Inv (Genv.globalenv p) need size (.State cs fb sp (i :: c) rs m) →
      Inv (Genv.globalenv p) need size (.State cs fb sp' c rs' m') := by
    rintro cs fb sp i c rs m sp' rs' m' ⟨⟨f,hf,hc⟩,x⟩
    exact ⟨⟨f,hf,(List.suffix_cons i c).trans hc⟩,x⟩
  have jump : ∀ {cs fb sp c rs m sp' rs' m' l c' g}, Inv (Genv.globalenv p) need size (.State cs fb sp c rs m) →
      Genv.find_funct_ptr (Genv.globalenv p) fb = some (.Internal g) → Mach.find_label l g.fn_code = some c' →
      Inv (Genv.globalenv p) need size (.State cs fb sp' c' rs' m') := by
    rintro cs fb sp c rs m sp' rs' m' l c' g ⟨⟨f,hf,hc⟩,x⟩ hg hl
    exact ⟨⟨g,hg,find_label_tail _ _ _ hl⟩,x⟩
  have call : ∀ {fb f i c sg ros rs f'} (k : Int), Genv.find_funct_ptr (Genv.globalenv p) fb = some (.Internal f) →
      i :: c <:+ f.fn_code → (∀ fs, (match i with
        | .Mcall sg ros => (callees (Genv.globalenv p) fs sg ros).map fun b => (f.fn_stacksize,b)
        | .Mtailcall sg ros => (callees (Genv.globalenv p) fs sg ros).map fun b => (0,b)
        | _ => []) = (callees (Genv.globalenv p) fs sg ros).map fun b => (k,b)) →
      find_function_ptr (Genv.globalenv p) ros rs = some f' →
      @Host.agrees (host cfg p) (Genv.globalenv p) f' sg → k + need f' ≤ need fb := by
    intro fb f i c sg ros rs f' k hf hc eq hfind hsig
    obtain ⟨fd,hfd,sig⟩ := hsig rfl
    have := covered ok hf
    simp only [covers,Bool.and_eq_true] at this
    have := List.all_eq_true.mp this.2 (k,f') (List.mem_flatMap.mpr ⟨i,hc.subset List.mem_cons_self,?_⟩)
    · exact of_decide_eq_true this
    · exact (eq _) ▸ List.mem_map.mpr ⟨f',reaches hfind hfd sig,rfl⟩
  cases st with
  | exec_Mcall cs fb sp sg ros c rs m f f' o hsig hfind hfun hra =>
    have le := call f.fn_stacksize hfun (by obtain ⟨⟨g,hg,hc⟩,_⟩ := h; rw [hfun] at hg; cases hg; exact hc)
      (fun _ => rfl) hfind hsig
    obtain ⟨fd,hfd,_⟩ := hsig rfl
    have fine := next (sp' := sp) (rs' := rs) (m' := m) h
    have n0 := nonneg ok hfd
    obtain ⟨_,le',_⟩ := h
    have : used (Genv.globalenv p) (.Stackframe fb sp (.Vptr fb o) c :: cs) =
        f.fn_stacksize + used (Genv.globalenv p) cs := by simp only [used,frameSize,hfun]
    refine ⟨fine,?_,fun _ _ => ?_⟩ <;> rw [this] <;> omega
  | exec_Mtailcall cs fb b o sg ros c rs m f f' m₁ hsig hfind hfun hk hr free =>
    have le := call 0 hfun (by obtain ⟨⟨g,hg,hc⟩,_⟩ := h; rw [hfun] at hg; cases hg; exact hc)
      (fun _ => rfl) hfind hsig
    obtain ⟨_,le',fine⟩ := h
    exact ⟨fine,fine.used ok nn,fun _ _ => by omega⟩
  | exec_Mreturn => exact ⟨h.2.2,h.2.2.used ok nn⟩
  | exec_Mgoto _ _ _ _ _ _ _ _ _ hf hl => exact jump h hf hl
  | exec_Mcond_true _ _ _ _ _ _ _ _ _ _ _ _ _ hf hl => exact jump h hf hl
  | exec_Mjumptable _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf hl => exact jump h hf hl
  | exec_function_internal cs fb rs m f m₁ m₂ m₃ b _ hfun =>
    exact ⟨⟨f,hfun,List.suffix_refl _⟩,h.2.2 _ hfun,h.1⟩
  | exec_function_external => exact ⟨h.1,h.2.1⟩
  | exec_return => exact h.1
  | _ => exact next h

theorem Inv.star (ok : check (Genv.globalenv p) need = true) (nn : 0 ≤ size) {s s' : State} {t : LCC.Trace}
    (run : (OneStack.semantics cfg ext ra p).Star s t s') (h : Inv (Genv.globalenv p) need size s) :
    Inv (Genv.globalenv p) need size s' := by
  induction run with
  | refl => exact h
  | step st _ _ ih =>
    obtain ⟨_,st,rfl⟩ := st
    exact ih (Inv.step ok nn st h)

/-- The bound holds for every run. -/
theorem fits {n : Int} (ok : bound p = some n) (nn : 0 ≤ size) (le : n ≤ size) : Fits cfg ext ra p size := by
  unfold bound at ok
  dsimp only at ok
  split at ok <;> try contradiction
  next hc =>
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp ok
  intro s t s' init run
  refine (Inv.star hc nn run ?_).depth hc
  cases init with | initial_state_intro fb m₀ hm hs =>
  rw [hb] at hs; cases hs
  exact ⟨trivial,nn,fun _ _ => by simp only [used]; omega⟩

end LCC.ARM.StackNeed
