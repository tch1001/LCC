/- CompCert backend/Tunneling.v and Tunnelingproof.v for ARM. Branches to
   branches go straight to the final target, and conditional branches with a
   single target disappear. No ARM condition destroys a register, so the
   simulation relates equal registers and memories. -/
import LCC.ARM.LTL
import LCC.Lib.UnionFind

namespace LCC.ARM.Tunneling

open LTL Smallstep

def record_branch (u : UF.t) (pc : Node) (bb : LTL.Block) : UF.t :=
  match bb with
  | .Lbranch s :: _ => UF.union u pc s
  | _ => u

def record_branches (f : Function) : UF.t := PTree.fold record_branch f.fn_code UF.empty

abbrev CondState := (Code × UF.t) × Bool

def record_cond (st : CondState) (pc : Node) (bb : LTL.Block) : CondState :=
  match bb with
  | .Lcond _ _ s₁ s₂ :: _ =>
    if UF.repr st.1.2 s₁ = UF.repr st.1.2 s₂ then
      ((PTree.remove pc st.1.1,UF.union st.1.2 pc s₁),true)
    else st
  | _ => st

def record_conds_1 (cu : Code × UF.t) : CondState := PTree.fold record_cond cu.1 (cu,false)

/-- Every round that changes something removes a block, so the number of
    blocks bounds the number of rounds. -/
def record_conds_loop : Nat → Code × UF.t → UF.t
  | 0, cu => cu.2
  | n+1, cu =>
    let next := record_conds_1 cu
    if next.2 then record_conds_loop n next.1 else next.1.2

def record_conds (cu : Code × UF.t) : UF.t := record_conds_loop ((PTree.elements cu.1).length + 1) cu

def record_gotos (f : Function) : UF.t := record_conds (f.fn_code,record_branches f)

def tunnel_instr (u : UF.t) : Instruction → Instruction
  | .Lbranch s => .Lbranch (UF.repr u s)
  | .Lcond cond args s₁ s₂ =>
    if UF.repr u s₁ = UF.repr u s₂ then .Lbranch (UF.repr u s₁)
    else .Lcond cond args (UF.repr u s₁) (UF.repr u s₂)
  | .Ljumptable arg table => .Ljumptable arg (table.map (UF.repr u))
  | i => i

def tunnel_block (u : UF.t) (bb : LTL.Block) : LTL.Block := bb.map (tunnel_instr u)

def transf_function (f : Function) : Function :=
  let u := record_gotos f
  ⟨f.fn_sig,f.fn_stacksize,PTree.map1 (tunnel_block u) f.fn_code,UF.repr u f.fn_entrypoint⟩

def transf_program (p : LTL.Program) : LTL.Program := p.map (LCC.transf_fundef transf_function)

/-! ## Branch classes

A block that starts with a branch, conditional or not, can be skipped if all
its successors are in one class. The number `n` counts the skipped branches,
which rules out an endless chain of them. -/

def edges : LTL.Block → List Node
  | .Lbranch s :: _ => [s]
  | .Lcond _ _ s₁ s₂ :: _ => [s₁,s₂]
  | _ => []

def edgesAt (c : Code) (pc : Node) : List Node := ((PTree.get pc c).map edges).getD []

def Valid (e : Node → List Node) (u : UF.t) (n : Node → Nat) : Prop :=
  ∀ pc, UF.repr u pc = pc ∨
    (e pc ≠ [] ∧ ∀ s ∈ e pc, UF.repr u s = UF.repr u pc ∧ n s < n pc)

theorem repr_union (u : UF.t) {pc : Node} (hpc : UF.repr u pc = pc) (s x : Node) :
    UF.repr (UF.union u pc s) x = if UF.repr u x = pc then UF.repr u s else UF.repr u x := by
  split
  · next h => exact UF.repr_union_2 _ _ _ _ (h.trans hpc.symm)
  · next h => exact UF.repr_union_1 _ _ _ _ (by rw [hpc]; exact h)

theorem Valid.union {e : Node → List Node} {u : UF.t} {n : Node → Nat} (h : Valid e u n)
    {pc s : Node} (hpc : UF.repr u pc = pc) (hs : s ∈ e pc)
    (same : ∀ s' ∈ e pc, UF.repr u s' = UF.repr u s) : ∃ n', Valid e (UF.union u pc s) n' := by
  have bound (l : List Node) : ∃ M, ∀ s ∈ l, n s ≤ M := by
    induction l with
    | nil => exact ⟨0,fun _ h => by cases h⟩
    | cons a l ih =>
      obtain ⟨M,hM⟩ := ih
      refine ⟨n a + M,fun s hs => ?_⟩
      rcases List.mem_cons.mp hs with rfl|hs
      · omega
      · have := hM s hs; omega
  obtain ⟨M,hM⟩ := bound (e pc)
  by_cases self : UF.repr u s = pc
  · refine ⟨n,fun p => ?_⟩
    have eq (x : Node) : UF.repr (UF.union u pc s) x = UF.repr u x := by
      rw [repr_union u hpc]
      split
      · next h => rw [self,h]
      · rfl
    simp only [eq]
    exact h p
  · refine ⟨fun x => if UF.repr u x = pc then n x + M + 1 else n x,fun p => ?_⟩
    simp only [repr_union u hpc]
    by_cases hp : p = pc
    · subst hp
      refine .inr ⟨List.ne_nil_of_mem hs,fun s' hs' => ?_⟩
      have := hM s' hs'
      simp only [same s' hs',self,hpc,↓reduceIte,true_and]
      omega
    · rcases h p with h|⟨ne,h⟩
      · exact .inl (by rw [if_neg (by rw [h]; exact hp),h])
      · refine .inr ⟨ne,fun s' hs' => ?_⟩
        obtain ⟨eq,lt⟩ := h s' hs'
        rw [eq]
        refine ⟨rfl,?_⟩
        split <;> omega

def isBranch : LTL.Block → Bool
  | .Lbranch _ :: _ => true
  | _ => false

theorem fold_branches {e : Node → List Node} (l : List (Node × LTL.Block))
    (nd : (l.map (·.1)).Nodup) (code : ∀ p ∈ l, e p.1 = edges p.2) (u : UF.t)
    (hl : ∀ p ∈ l, UF.repr u p.1 = p.1) (keep : Node → Prop)
    (hk : ∀ pc, keep pc → UF.repr u pc = pc) (apart : ∀ p ∈ l, isBranch p.2 → ¬ keep p.1)
    (hv : ∃ n, Valid e u n) :
    let u' := l.foldl (fun u p => record_branch u p.1 p.2) u
    (∃ n, Valid e u' n) ∧ ∀ pc, keep pc → UF.repr u' pc = pc := by
  induction l generalizing u with
  | nil => exact ⟨hv,hk⟩
  | cons a l ih =>
    obtain ⟨pc,bb⟩ := a
    have fresh := List.nodup_cons.mp nd
    have ha := hl _ (.head _)
    have next := ih fresh.2 (fun p hp => code p (.tail _ hp))
    have hl' := fun p hp => hl p (.tail _ hp)
    have ap' := fun p hp => apart p (.tail _ hp)
    simp only [List.foldl_cons]
    unfold record_branch
    split
    · next s bb' =>
      obtain ⟨n,hn⟩ := hv
      have edge : e pc = [s] := code _ (.head _)
      refine next _ (fun p hp => ?_) (fun q hq => ?_) ap'
        (hn.union ha (by rw [edge]; exact .head _) (by rw [edge]; simp))
      · rw [repr_union u ha,if_neg,hl' p hp]
        rw [hl' p hp]
        exact fun e => fresh.1 (List.mem_map.mpr ⟨p,hp,e⟩)
      · rw [repr_union u ha,if_neg,hk q hq]
        rw [hk q hq]
        exact fun e => apart _ (.head _) rfl (e ▸ hq)
    · exact next _ hl' hk ap' hv

/-- What the rounds over conditional branches maintain: the remaining blocks
    come from the function and, unless they are plain branches, still stand
    for themselves. -/
def Inv (code c : LTL.Code) (u : UF.t) : Prop :=
  (∀ pc bb, PTree.get pc c = some bb →
    PTree.get pc code = some bb ∧ (isBranch bb = false → UF.repr u pc = pc)) ∧
  ∃ n, Valid (edgesAt code) u n

theorem fold_conds {code : LTL.Code} (l : List (Node × LTL.Block)) (nd : (l.map (·.1)).Nodup)
    (st : CondState) (hl : ∀ p ∈ l, PTree.get p.1 st.1.1 = some p.2) (h : Inv code st.1.1 st.1.2) :
    let st' := l.foldl (fun st p => record_cond st p.1 p.2) st
    Inv code st'.1.1 st'.1.2 := by
  induction l generalizing st with
  | nil => exact h
  | cons a l ih =>
    obtain ⟨pc,bb⟩ := a
    obtain ⟨⟨c,u⟩,b⟩ := st
    have fresh := List.nodup_cons.mp nd
    have hl' := fun p hp => hl p (.tail _ hp)
    simp only [List.foldl_cons]
    unfold record_cond
    split
    · next cond args s₁ s₂ bb' =>
      dsimp only at h hl hl' ⊢
      split
      · next same =>
        obtain ⟨hc,hpc⟩ := h.1 _ _ (hl _ (.head _))
        have hpc := hpc rfl
        have edge : edgesAt code pc = [s₁,s₂] := by simp [edgesAt,hc,edges]
        obtain ⟨n,hn⟩ := h.2
        refine ih fresh.2 _ (fun p hp => ?_) ⟨fun q bq hq => ?_,
          hn.union hpc (by rw [edge]; exact .head _) (by rw [edge]; simp [same])⟩
        · dsimp only
          rw [PTree.gro _ _ _ fun e => fresh.1 (List.mem_map.mpr ⟨p,hp,e⟩)]
          exact hl' p hp
        · dsimp only at hq ⊢
          rw [PTree.grspec] at hq
          split at hq
          · cases hq
          · next ne =>
            obtain ⟨hq,hr⟩ := h.1 _ _ hq
            refine ⟨hq,fun br => ?_⟩
            rw [repr_union u hpc,if_neg (by rw [hr br]; exact ne),hr br]
      · exact ih fresh.2 _ hl' h
    · exact ih fresh.2 _ hl' h

theorem elements_nodup {A : Type} (m : PTree.t A) : ((PTree.elements m).map (·.1)).Nodup := by
  have aux {l : List Pos} (h : ListNorepet l) : l.Nodup := by
    induction h with
    | nil => exact .nil
    | cons h _ ih => exact List.nodup_cons.mpr ⟨h,ih⟩
  exact aux (PTree.elements_keys_norepet m)

theorem record_conds_1_inv {code c : LTL.Code} {u : UF.t} (h : Inv code c u) :
    Inv code (record_conds_1 (c,u)).1.1 (record_conds_1 (c,u)).1.2 := by
  unfold record_conds_1
  rw [PTree.fold_spec]
  exact fold_conds _ (elements_nodup c) _ (fun p hp => PTree.elements_complete _ _ _ hp) h

theorem record_conds_loop_inv {code : LTL.Code} (n : Nat) {c : LTL.Code} {u : UF.t}
    (h : Inv code c u) : ∃ n', Valid (edgesAt code) (record_conds_loop n (c,u)) n' := by
  induction n generalizing c u with
  | zero => exact h.2
  | succ n ih =>
    have next := record_conds_1_inv h
    unfold record_conds_loop
    dsimp only
    split
    · exact ih next
    · exact next.2

/-- `record_gotos_correct`. -/
theorem record_gotos_valid (f : LTL.Function) :
    ∃ n, Valid (edgesAt f.fn_code) (record_gotos f) n := by
  refine record_conds_loop_inv _ ?_
  unfold record_branches
  rw [PTree.fold_spec]
  have h := fold_branches (e := edgesAt f.fn_code) (PTree.elements f.fn_code) (elements_nodup _)
    (fun p hp => by simp [edgesAt,PTree.elements_complete _ _ _ hp]) UF.empty
    (fun _ _ => UF.repr_empty _)
    (fun pc => ∃ bb, PTree.get pc f.fn_code = some bb ∧ isBranch bb = false)
    (fun _ _ => UF.repr_empty _)
    (fun p hp br ⟨bb,hc,nb⟩ => by
      rw [PTree.elements_complete _ _ _ hp] at hc
      cases hc
      simp [br] at nb)
    ⟨fun _ => 0,fun _ => .inl (UF.repr_empty _)⟩
  exact ⟨fun pc bb hc => ⟨hc,fun nb => h.2 pc ⟨bb,hc,nb⟩⟩,h.1⟩

/-- How many branches the tunnelled code skips from each program point. -/
noncomputable def depth (f : LTL.Function) : Node → Nat := Classical.choose (record_gotos_valid f)

theorem record_gotos_correct (f : LTL.Function) (pc : Node) :
    UF.repr (record_gotos f) pc = pc ∨ ∃ bb, PTree.get pc f.fn_code = some bb ∧ edges bb ≠ [] ∧
      ∀ s ∈ edges bb, UF.repr (record_gotos f) s = UF.repr (record_gotos f) pc ∧
        depth f s < depth f pc := by
  rcases Classical.choose_spec (record_gotos_valid f) pc with h|⟨ne,h⟩
  · exact .inl h
  · unfold edgesAt at ne h
    cases hc : PTree.get pc f.fn_code with
    | none => simp [hc] at ne
    | some bb =>
      simp only [hc,Option.map_some,Option.getD_some] at ne h
      exact .inr ⟨bb,rfl,ne,h⟩

/-! ## Simulation -/

inductive MatchFrame : LTL.Stackframe → LTL.Stackframe → Prop where
  | intro (f sp ls bb) :
      MatchFrame (.Stackframe f sp ls bb)
        (.Stackframe (transf_function f) sp ls (tunnel_block (record_gotos f) bb))

inductive Match : LTL.State → LTL.State → Prop where
  | state (s ts f sp pc ls m) (hs : ListForall2 MatchFrame s ts) :
      Match (.State s f sp pc ls m)
        (.State ts (transf_function f) sp (UF.repr (record_gotos f) pc) ls m)
  | block (s ts f sp bb ls m) (hs : ListForall2 MatchFrame s ts) :
      Match (.Block s f sp bb ls m)
        (.Block ts (transf_function f) sp (tunnel_block (record_gotos f) bb) ls m)
  | skipped (s ts f sp bb ls m pc) (hs : ListForall2 MatchFrame s ts) (ne : edges bb ≠ [])
      (hb : ∀ s ∈ edges bb, UF.repr (record_gotos f) s = pc) :
      Match (.Block s f sp bb ls m) (.State ts (transf_function f) sp pc ls m)
  | call (s ts f ls m) (hs : ListForall2 MatchFrame s ts) :
      Match (.Callstate s f ls m) (.Callstate ts (LCC.transf_fundef transf_function f) ls m)
  | ret (s ts ls m) (hs : ListForall2 MatchFrame s ts) :
      Match (.Returnstate s ls m) (.Returnstate ts ls m)

noncomputable def measure : LTL.State → Nat
  | .State _ f _ pc _ _ => 2 * depth f pc + 1
  | .Block _ f _ bb _ _ => 2 * ((edges bb).map (depth f)).foldr max 0 + 2
  | _ => 0

theorem le_max {l : List Nat} {n : Nat} (h : n ∈ l) : n ≤ l.foldr max 0 := by
  induction h with
  | head => exact Nat.le_max_left _ _
  | tail _ _ ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

theorem max_lt {l : List Nat} {n : Nat} (ne : l ≠ []) (h : ∀ x ∈ l, x < n) : l.foldr max 0 < n := by
  induction l with
  | nil => exact absurd rfl ne
  | cons a l ih =>
    refine Nat.max_lt.mpr ⟨h a (.head _),?_⟩
    cases l with
    | nil => exact Nat.zero_lt_of_lt (h a (.head _))
    | cons => exact ih (by simp) fun x hx => h x (.tail _ hx)

theorem parent_match {s ts : List LTL.Stackframe} (h : ListForall2 MatchFrame s ts) :
    LTL.parent_locset ts = LTL.parent_locset s := by
  cases h with
  | nil => rfl
  | cons h _ => cases h; rfl

theorem funsig_transf (f : LTL.Fundef) : LTL.funsig (LCC.transf_fundef transf_function f) = LTL.funsig f := by
  cases f <;> rfl

variable {cfg : Config} {ext : ExternalCall} {p : LTL.Program}

theorem translated (p : LTL.Program) :
    transform (fun x => .ok (LCC.transf_fundef transf_function x)) p = .ok (transf_program p) :=
  transform_total _ p

theorem step_simulation {s s' : LTL.State} {t : Trace} {q : LTL.State}
    (st : LTL.Step cfg ext (Genv.globalenv p) s t s') (hm : Match s q) :
    (∃ q', LTL.Step cfg ext (Genv.globalenv (transf_program p)) q t q' ∧ Match s' q') ∨
      (measure s' < measure s ∧ t = [] ∧ Match s' q) := by
  have env := transform_env (translated p)
  have callee {ros : Sum Mreg Ident} {rs : LTL.locset} {fd : LTL.Fundef}
      (hf : LTL.find_function (Genv.globalenv p) ros rs = some fd) :
      LTL.find_function (Genv.globalenv (transf_program p)) ros rs =
        some (LCC.transf_fundef transf_function fd) := by
    obtain ⟨tf,ht,e⟩ := env.callee hf
    cases e
    exact ht
  cases st with
  | start_block s f sp pc rs m bb hc =>
    cases hm with | state _ ts _ _ _ _ _ hs =>
    rcases record_gotos_correct f pc with e|⟨bb',hc',ne,h⟩
    · rw [e]
      exact .inl ⟨_,.start_block _ _ _ _ _ _ (tunnel_block (record_gotos f) bb)
        (by simp [transf_function,PTree.gmap1,hc]),.block _ _ _ _ _ _ _ hs⟩
    · cases hc.symm.trans hc'
      refine .inr ⟨?_,rfl,.skipped _ _ _ _ _ _ _ _ hs ne fun s hs => (h s hs).1⟩
      have := max_lt (l := (edges bb).map (depth f)) (n := depth f pc) (by simpa using ne)
        (by simpa using fun a ha => (h a ha).2)
      simp only [measure]
      omega
  | Lop s f sp op args res bb rs m v ev =>
    cases hm with
    | skipped _ _ _ _ _ _ _ _ _ ne => exact absurd rfl ne
    | block _ ts _ _ _ _ _ hs =>
    exact .inl ⟨_,.Lop _ _ _ _ _ _ _ _ _ _ (by rw [env.symbols]; exact ev),.block _ _ _ _ _ _ _ hs⟩
  | Lload s f sp chunk addr args dst bb rs m a v ha ld =>
    cases hm with
    | skipped _ _ _ _ _ _ _ _ _ ne => exact absurd rfl ne
    | block _ ts _ _ _ _ _ hs =>
    exact .inl ⟨_,.Lload _ _ _ _ _ _ _ _ _ _ _ _ ha ld,.block _ _ _ _ _ _ _ hs⟩
  | Lgetstack s f sp sl ofs ty dst bb rs m =>
    cases hm with
    | skipped _ _ _ _ _ _ _ _ _ ne => exact absurd rfl ne
    | block _ ts _ _ _ _ _ hs =>
    exact .inl ⟨_,.Lgetstack _ _ _ _ _ _ _ _ _ _,.block _ _ _ _ _ _ _ hs⟩
  | Lsetstack s f sp src sl ofs ty bb rs m =>
    cases hm with
    | skipped _ _ _ _ _ _ _ _ _ ne => exact absurd rfl ne
    | block _ ts _ _ _ _ _ hs =>
    exact .inl ⟨_,.Lsetstack _ _ _ _ _ _ _ _ _ _,.block _ _ _ _ _ _ _ hs⟩
  | Lstore s f sp chunk addr args src bb rs m a m' ha st =>
    cases hm with
    | skipped _ _ _ _ _ _ _ _ _ ne => exact absurd rfl ne
    | block _ ts _ _ _ _ _ hs =>
    exact .inl ⟨_,.Lstore _ _ _ _ _ _ _ _ _ _ _ _ ha st,.block _ _ _ _ _ _ _ hs⟩
  | Lcall s f sp ros bb rs m fd hf =>
    cases hm with
    | skipped _ _ _ _ _ _ _ _ _ ne => exact absurd rfl ne
    | block _ ts _ _ _ _ _ hs =>
    have st := LTL.Step.Lcall (cfg := cfg) (ext := ext) ts (transf_function f) sp ros
      (tunnel_block (record_gotos f) bb) rs m _ (callee hf)
    rw [funsig_transf] at st
    exact .inl ⟨_,st,.call _ _ _ _ _ (.cons (.intro _ _ _ _) hs)⟩
  | Ltailcall s f stk ros bb rs m fd m' hf free =>
    cases hm with
    | skipped _ _ _ _ _ _ _ _ _ ne => exact absurd rfl ne
    | block _ ts _ _ _ _ _ hs =>
    have st := LTL.Step.Ltailcall (cfg := cfg) (ext := ext) ts (transf_function f) stk ros
      (tunnel_block (record_gotos f) bb) rs m _ m'
      (by rw [parent_match hs]; exact callee hf) free
    rw [funsig_transf,parent_match hs] at st
    exact .inl ⟨_,st,.call _ _ _ _ _ hs⟩
  | Lbuiltin s f sp ef args res bb rs m vargs t vres m' ha call =>
    cases hm with
    | skipped _ _ _ _ _ _ _ _ _ ne => exact absurd rfl ne
    | block _ ts _ _ _ _ _ hs =>
    exact .inl ⟨_,.Lbuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [env.symbols]; exact ha)
      (by rw [env.senv]; exact call),.block _ _ _ _ _ _ _ hs⟩
  | Lbranch s f sp pc bb rs m =>
    cases hm with
    | block _ ts _ _ _ _ _ hs => exact .inl ⟨_,.Lbranch _ _ _ _ _ _ _,.state _ _ _ _ _ _ _ hs⟩
    | skipped _ ts _ _ _ _ _ q hs ne hb =>
      cases hb pc (.head _)
      refine .inr ⟨?_,rfl,.state _ _ _ _ _ _ _ hs⟩
      simp only [measure,edges,List.map,List.foldr]
      omega
  | Lcond s f sp cond args pc₁ pc₂ bb rs m b ev =>
    cases hm with
    | block _ ts _ _ _ _ _ hs =>
      by_cases e : UF.repr (record_gotos f) pc₁ = UF.repr (record_gotos f) pc₂
      · have eb : UF.repr (record_gotos f) (if b then pc₁ else pc₂) = UF.repr (record_gotos f) pc₁ := by
          cases b <;> simp [e]
        have hm := Match.state s ts f sp (if b then pc₁ else pc₂) rs m hs
        rw [eb] at hm
        simp only [tunnel_block,List.map,tunnel_instr,e,↓reduceIte]
        rw [← e]
        exact .inl ⟨_,.Lbranch _ _ _ _ _ _ _,hm⟩
      · simp only [tunnel_block,List.map,tunnel_instr,e,↓reduceIte]
        refine .inl ⟨_,.Lcond _ _ _ _ _ _ _ _ _ _ b ev,?_⟩
        have hm := Match.state s ts f sp (if b then pc₁ else pc₂) rs m hs
        cases b <;> exact hm
    | skipped _ ts _ _ _ _ _ q hs ne hb =>
      have mem : (if b then pc₁ else pc₂) ∈ [pc₁,pc₂] := by cases b <;> simp
      cases hb _ mem
      refine .inr ⟨?_,rfl,.state _ _ _ _ _ _ _ hs⟩
      have := le_max (List.mem_map_of_mem (f := depth f) mem)
      simp only [measure,edges]
      omega
  | Ljumptable s f sp arg table bb rs m n pc ha hn =>
    cases hm with
    | skipped _ _ _ _ _ _ _ _ _ ne => exact absurd rfl ne
    | block _ ts _ _ _ _ _ hs =>
    exact .inl ⟨_,.Ljumptable _ _ _ _ _ _ _ _ n _ ha (by simp [hn]),.state _ _ _ _ _ _ _ hs⟩
  | Lreturn s f stk bb rs m m' free =>
    cases hm with
    | skipped _ _ _ _ _ _ _ _ _ ne => exact absurd rfl ne
    | block _ ts _ _ _ _ _ hs =>
    have st := LTL.Step.Lreturn (cfg := cfg) (ext := ext) (ge := Genv.globalenv (transf_program p))
      ts (transf_function f) stk (tunnel_block (record_gotos f) bb) rs m m' free
    rw [parent_match hs] at st
    exact .inl ⟨_,st,.ret _ _ _ _ hs⟩
  | function_internal s f rs m m' stk al =>
    cases hm with | call _ ts _ _ _ hs =>
    exact .inl ⟨_,.function_internal _ _ _ _ m' stk al,.state _ _ _ _ _ _ _ hs⟩
  | function_external s ef t v rs m m' call =>
    cases hm with | call _ ts _ _ _ hs =>
    exact .inl ⟨_,.function_external _ _ _ _ _ _ _ (by rw [env.senv]; exact call),.ret _ _ _ _ hs⟩
  | «return» s f sp rs₀ bb rs m =>
    cases hm with | ret _ ts _ _ hs =>
    cases hs with | cons h hs =>
    cases h
    exact .inl ⟨_,.return _ _ _ _ _ _ _,.block _ _ _ _ _ _ _ hs⟩

theorem transf_program_correct (cfg : Config) (ext : ExternalCall) (p : LTL.Program) :
    ForwardSimulation (LTL.semantics cfg ext p) (LTL.semantics cfg ext (transf_program p)) := by
  have env := transform_env (translated p)
  refine forward_simulation_opt (L₁ := LTL.semantics cfg ext p)
    (L₂ := LTL.semantics cfg ext (transf_program p))
    (transform_public (translated p)) Match ?_ ?_ measure ?_
  · intro s init
    cases init with | intro b f m hm hs hf sig =>
    obtain ⟨tf,ht,e⟩ := env.funcs _ _ hf
    cases e
    exact ⟨_,.intro _ _ _ ((transform_mem (translated p) cfg).trans hm)
      (by rw [env.symbols]; exact hs) ht ((funsig_transf f).trans sig),.call _ _ _ _ _ .nil⟩
  · intro s q n h fin
    cases fin
    cases h with | ret _ _ _ _ hs =>
    cases hs
    exact .intro _ _ _ ‹_›
  · rintro s _ s' ⟨t,st,rfl⟩ q hm
    rcases step_simulation st hm with ⟨q',st,hm⟩|⟨lt,rfl,hm'⟩
    · exact .inl ⟨q',⟨t,st,rfl⟩,hm⟩
    · exact .inr ⟨lt,rfl,hm'⟩

end LCC.ARM.Tunneling
