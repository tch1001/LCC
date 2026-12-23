/- CompCert backend/Linearize.v for ARM. The order of the basic blocks is a
   parameter: the pass checks that it lists every reachable block once. -/
import LCC.ARM.LTL
import LCC.Backend.Kildall
import LCC.Lib.FSetAVLplus

namespace LCC.ARM.Linearize

abbrev Nodeset := FSetAVLplus.t Pos

/-- `Linearize.enumerate_aux`, an untrusted function. -/
abbrev Oracle := LTL.Function → PMap.t Bool → List LTL.Node

def reachable_aux (f : LTL.Function) : Option (PMap.t Bool) :=
  DataflowSolver.fixpoint (σ := NodeSetForward) f.fn_code LTL.successors_block
    (fun _ reachable => reachable) f.fn_entrypoint true

/-- If the solver gives up, every node counts as reachable. -/
def reachable (f : LTL.Function) : PMap.t Bool := (reachable_aux f).getD (PMap.init true)

/-- The set of a list without duplicates. -/
def nodeset_of_list : List LTL.Node → Nodeset → Res Nodeset
  | [], s => .ok s
  | pc :: l, s =>
    if FSetAVLplus.mem pc s then .error (msg "Linearize: duplicates in enumeration")
    else nodeset_of_list l (FSetAVLplus.add pc s)

def check_reachable (f : LTL.Function) (reach : PMap.t Bool) (s : Nodeset) : Bool :=
  (PTree.elements f.fn_code).all fun p => !PMap.get p.1 reach || FSetAVLplus.mem p.1 s

def enumerate (oracle : Oracle) (f : LTL.Function) : Res (List LTL.Node) :=
  let reach := reachable f
  let enum := oracle f reach
  match nodeset_of_list enum FSetAVLplus.empty with
  | .error e => .error e
  | .ok s => if check_reachable f reach s then .ok enum else .error (msg "Linearize: wrong enumeration")

def starts_with (l : Linear.Label) : Linear.Code → Bool
  | .Llabel l' :: k => if l = l' then true else starts_with l k
  | _ => false

def add_branch (s : Linear.Label) (k : Linear.Code) : Linear.Code :=
  if starts_with s k then k else .Lgoto s :: k

def linearize_block : LTL.Block → Linear.Code → Linear.Code
  | [], k => k
  | .Lop op args res :: bb, k => .Lop op args res :: linearize_block bb k
  | .Lload chunk addr args dst :: bb, k => .Lload chunk addr args dst :: linearize_block bb k
  | .Lgetstack sl ofs ty dst :: bb, k => .Lgetstack sl ofs ty dst :: linearize_block bb k
  | .Lsetstack src sl ofs ty :: bb, k => .Lsetstack src sl ofs ty :: linearize_block bb k
  | .Lstore chunk addr args src :: bb, k => .Lstore chunk addr args src :: linearize_block bb k
  | .Lcall sig ros :: bb, k => .Lcall sig ros :: linearize_block bb k
  | .Ltailcall sig ros :: _, k => .Ltailcall sig ros :: k
  | .Lbuiltin ef args res :: bb, k => .Lbuiltin ef args res :: linearize_block bb k
  | .Lbranch s :: _, k => add_branch s k
  | .Lcond cond args ifso ifnot :: _, k =>
    if starts_with ifso k then .Lcond (negate_condition cond) args ifnot :: add_branch ifso k
    else .Lcond cond args ifso :: add_branch ifnot k
  | .Ljumptable arg table :: _, k => .Ljumptable arg table :: k
  | .Lreturn :: _, k => .Lreturn :: k

def linearize_node (f : LTL.Function) (pc : LTL.Node) (k : Linear.Code) : Linear.Code :=
  match PTree.get pc f.fn_code with
  | none => k
  | some bb => .Llabel pc :: linearize_block bb k

def linearize_body (f : LTL.Function) (enum : List LTL.Node) : Linear.Code :=
  enum.foldr (linearize_node f) []

def transf_function (oracle : Oracle) (f : LTL.Function) : Res Linear.Function :=
  match enumerate oracle f with
  | .error e => .error e
  | .ok enum => .ok ⟨f.fn_sig,f.fn_stacksize,add_branch f.fn_entrypoint (linearize_body f enum)⟩

def transf_fundef (oracle : Oracle) : LTL.Fundef → Res Linear.Fundef :=
  transf_partial_fundef (transf_function oracle)

def transf_program (oracle : Oracle) (p : LTL.Program) : Res Linear.Program :=
  transform (transf_fundef oracle) p

/-! ## Reachability and the enumeration -/

theorem reachable_entry (f : LTL.Function) : PMap.get f.fn_entrypoint (reachable f) = true := by
  unfold reachable
  cases h : reachable_aux f with
  | none => exact PMap.gi _ _
  | some r => exact (DataflowSolver.fixpoint_entry _ _ _ _ _ _ h).elim id id

theorem reachable_successor {f : LTL.Function} {pc pc' : LTL.Node} {bb : LTL.Block}
    (hc : PTree.get pc f.fn_code = some bb) (hs : pc' ∈ LTL.successors_block bb)
    (hr : PMap.get pc (reachable f) = true) : PMap.get pc' (reachable f) = true := by
  unfold reachable at hr ⊢
  cases h : reachable_aux f with
  | none => exact PMap.gi _ _
  | some r =>
    rw [h] at hr
    have := DataflowSolver.fixpoint_solution _ _ _ _ _ _ _ _ _ h hc hs (fun _ => rfl)
    exact this.elim (fun e => e.trans hr) id

theorem nodeset_correct {l : List LTL.Node} {s s' : Nodeset} (h : nodeset_of_list l s = .ok s') :
    l.Nodup ∧ (∀ pc, FSetAVLplus.In pc s' ↔ FSetAVLplus.In pc s ∨ pc ∈ l) ∧
      ∀ pc ∈ l, ¬ FSetAVLplus.In pc s := by
  induction l generalizing s with
  | nil => cases h; simp
  | cons a l ih =>
    rw [nodeset_of_list] at h
    split at h <;> try contradiction
    next fresh =>
    obtain ⟨nd,mem,new⟩ := ih h
    refine ⟨List.nodup_cons.mpr ⟨fun hl => new a hl (FSetAVLplus.in_add.mpr (.inl rfl)),nd⟩,?_,?_⟩
    · intro pc
      rw [mem,FSetAVLplus.in_add,List.mem_cons,eq_comm (a := a)]
      grind
    · intro pc hl hs
      rcases List.mem_cons.mp hl with rfl|hl
      · exact fresh (FSetAVLplus.mem_1 hs)
      · exact new pc hl (FSetAVLplus.in_add.mpr (.inr hs))

theorem enumerate_correct {oracle : Oracle} {f : LTL.Function} {enum : List LTL.Node}
    (h : enumerate oracle f = .ok enum) :
    enum.Nodup ∧ ∀ pc bb, PTree.get pc f.fn_code = some bb →
      PMap.get pc (reachable f) = true → pc ∈ enum := by
  unfold enumerate at h
  dsimp only at h
  split at h <;> try contradiction
  next s hs =>
  split at h <;> try contradiction
  next ok =>
  cases h
  obtain ⟨nd,mem,_⟩ := nodeset_correct hs
  refine ⟨nd,fun pc bb hc hr => ?_⟩
  have := List.all_eq_true.mp ok (pc,bb) (PTree.elements_correct _ _ _ hc)
  simp only [hr,Bool.not_true,Bool.false_or] at this
  exact ((mem pc).mp (FSetAVLplus.mem_2 this)).resolve_left (FSetAVLplus.in_empty pc)

/-! ## Labels of the generated code -/

def labels (c : Linear.Code) : List Linear.Label :=
  c.filterMap fun | .Llabel l => some l | _ => none

theorem labels_add_branch (s : Linear.Label) (k : Linear.Code) : labels (add_branch s k) = labels k := by
  unfold add_branch
  split <;> rfl

theorem labels_block (bb : LTL.Block) (k : Linear.Code) : labels (linearize_block bb k) = labels k := by
  induction bb with
  | nil => rfl
  | cons i bb ih =>
    cases i <;> simp only [linearize_block] <;> try first | rfl | exact ih
    · exact labels_add_branch _ _
    · split <;> exact labels_add_branch _ _

theorem labels_body (f : LTL.Function) (enum : List LTL.Node) :
    (labels (linearize_body f enum)).Sublist enum := by
  induction enum with
  | nil => exact .slnil
  | cons pc enum ih =>
    simp only [linearize_body,List.foldr_cons,linearize_node]
    split
    · exact ih.cons _
    · change (pc :: labels (linearize_block _ _)).Sublist _
      rw [labels_block]
      exact ih.cons₂ _

theorem suffix_add_branch (s : Linear.Label) (k : Linear.Code) : k <:+ add_branch s k := by
  unfold add_branch
  split
  · exact List.suffix_refl _
  · exact List.suffix_cons _ _

theorem suffix_block (bb : LTL.Block) (k : Linear.Code) : k <:+ linearize_block bb k := by
  induction bb with
  | nil => exact List.suffix_refl _
  | cons i bb ih =>
    cases i <;> simp only [linearize_block] <;>
      try first | exact List.suffix_cons _ _ | exact ih.trans (List.suffix_cons _ _)
    · exact suffix_add_branch _ _
    · split <;> exact (suffix_add_branch _ _).trans (List.suffix_cons _ _)

theorem find_label_suffix {l : Linear.Label} {c c' : Linear.Code}
    (h : Linear.find_label l c = some c') : c' <:+ c := by
  induction c with
  | nil => cases h
  | cons i c ih =>
    rw [Linear.find_label] at h
    split at h
    · cases h; exact List.suffix_cons _ _
    · exact (ih h).trans (List.suffix_cons _ _)

/-- Execution that falls through a label meets the code that a jump to the
    label reaches, since no label occurs twice. -/
theorem find_label_unique {l : Linear.Label} {c k : Linear.Code} (nd : (labels c).Nodup)
    (h : .Llabel l :: k <:+ c) : Linear.find_label l c = some k := by
  obtain ⟨pre,rfl⟩ := h
  induction pre with
  | nil => simp [Linear.find_label,Linear.is_label]
  | cons i pre ih =>
    rw [List.cons_append,Linear.find_label]
    have : Linear.is_label l i = false := by
      cases i <;> try rfl
      next l' =>
      have nd : (l' :: labels (pre ++ .Llabel l :: k)).Nodup := nd
      have : l' ≠ l := by
        rintro rfl
        exact (List.nodup_cons.mp nd).1 (List.mem_filterMap.mpr ⟨.Llabel l',by simp,rfl⟩)
      simpa [Linear.is_label] using this.symm
    rw [this]
    refine ih ?_
    cases i <;> first | exact nd | exact (List.nodup_cons.mp nd).2

theorem find_label_add_branch (l s : Linear.Label) (k : Linear.Code) :
    Linear.find_label l (add_branch s k) = Linear.find_label l k := by
  unfold add_branch
  split <;> rfl

theorem find_label_block (l : Linear.Label) (bb : LTL.Block) (k : Linear.Code) :
    Linear.find_label l (linearize_block bb k) = Linear.find_label l k := by
  induction bb with
  | nil => rfl
  | cons i bb ih =>
    cases i <;> simp only [linearize_block] <;> try first | rfl | exact ih
    · exact find_label_add_branch _ _ _
    · split <;> exact find_label_add_branch _ _ _

theorem find_label_body {f : LTL.Function} {enum : List LTL.Node} {pc : LTL.Node} {bb : LTL.Block}
    (hc : PTree.get pc f.fn_code = some bb) (h : pc ∈ enum) :
    ∃ k, Linear.find_label pc (linearize_body f enum) = some (linearize_block bb k) := by
  induction enum with
  | nil => cases h
  | cons a enum ih =>
    simp only [linearize_body,List.foldr_cons,linearize_node]
    by_cases e : a = pc
    · subst e
      rw [hc]
      exact ⟨linearize_body f enum,by simp [Linear.find_label,Linear.is_label,linearize_body]⟩
    · obtain ⟨k,hk⟩ := ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))
      split
      · exact ⟨k,hk⟩
      · refine ⟨k,?_⟩
        rw [Linear.find_label,if_neg (by simpa [Linear.is_label] using Ne.symm e),find_label_block]
        exact hk

/-! ## What a successful translation gives -/

variable {oracle : Oracle} {f : LTL.Function} {tf : Linear.Function}

theorem transf_function_inv (h : transf_function oracle f = .ok tf) :
    ∃ enum, enumerate oracle f = .ok enum ∧
      tf = ⟨f.fn_sig,f.fn_stacksize,add_branch f.fn_entrypoint (linearize_body f enum)⟩ := by
  unfold transf_function at h
  split at h <;> cases h
  exact ⟨_,‹_›,rfl⟩

theorem labels_nodup (h : transf_function oracle f = .ok tf) : (labels tf.fn_code).Nodup := by
  obtain ⟨enum,he,rfl⟩ := transf_function_inv h
  simp only [labels_add_branch]
  exact (enumerate_correct he).1.sublist (labels_body f enum)

theorem find_label_function (h : transf_function oracle f = .ok tf) {pc : LTL.Node} {bb : LTL.Block}
    (hc : PTree.get pc f.fn_code = some bb) (hr : PMap.get pc (reachable f) = true) :
    ∃ k, Linear.find_label pc tf.fn_code = some (linearize_block bb k) ∧ k <:+ tf.fn_code := by
  obtain ⟨enum,he,rfl⟩ := transf_function_inv h
  obtain ⟨k,hk⟩ := find_label_body hc ((enumerate_correct he).2 pc bb hc hr)
  have hk : Linear.find_label pc (add_branch f.fn_entrypoint (linearize_body f enum)) = _ :=
    (find_label_add_branch _ _ _).trans hk
  exact ⟨k,hk,(suffix_block bb k).trans (find_label_suffix hk)⟩

end LCC.ARM.Linearize
