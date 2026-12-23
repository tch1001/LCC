/- Frames in separate blocks are simulated by frames in one block. A memory
   injection places the frame of each active function below the frame of
   its caller. -/
import LCC.ARM.OneStack
import LCC.ARM.EvalInject
import LCC.ARM.InjectionAlloc
import LCC.ARM.Separation

namespace LCC.ARM.OneStack
open Mach Separation

variable {cfg : Config} {ext : ExternalCall}

/-! ## Registers -/

def Regs (j : Meminj) (rs rs' : regset) : Prop := ∀ r, Val.inject j (rs r) (rs' r)

namespace Regs
variable {j j' : Meminj} {rs rs' : regset} {v w : Val}

theorem set (h : Regs j rs rs') (hv : Val.inject j v w) (r : Mreg) :
    Regs j (Regmap.set r v rs) (Regmap.set r w rs') := by
  intro x; unfold Regmap.set; split
  · exact hv
  · exact h x

theorem undef (h : Regs j rs rs') : ∀ l, Regs j (undef_regs l rs) (undef_regs l rs')
  | [] => h
  | r :: l => (undef h l).set (.undef _) r

theorem list (h : Regs j rs rs') (l : List Mreg) : Val.inject_list j (reglist rs l) (reglist rs' l) := by
  induction l with
  | nil => exact .nil
  | cons r l ih => exact .cons (h r) ih

theorem pair (h : Regs j rs rs') (p : Rpair Mreg) (hv : Val.inject j v w) :
    Regs j (set_pair p v rs) (set_pair p w rs') := by
  cases p with
  | One r => exact h.set hv r
  | Twolong a b => exact (h.set hv.hiword a).set hv.loword b

theorem res (x : BuiltinRes Mreg) : ∀ {rs rs' : regset} {v w : Val}, Regs j rs rs' → Val.inject j v w →
    Regs j (set_res x v rs) (set_res x w rs') := by
  induction x with
  | BR r => intro _ _ _ _ h hv; exact h.set hv r
  | BR_none => intro _ _ _ _ h _; exact h
  | BR_splitlong hi lo ihh ihl => intro _ _ _ _ h hv; exact ihl (ihh h hv.hiword) hv.loword

theorem caller (h : Regs j rs rs') : Regs j (undef_caller_save_regs rs) (undef_caller_save_regs rs') := by
  intro r; unfold undef_caller_save_regs; split
  · exact h r
  · exact .undef _

theorem incr (h : Regs j rs rs') (up : inject_incr j j') : Regs j' rs rs' := fun r => (h r).incr up

theorem filter (h : Regs j rs rs') (k : Mreg → Kind) : Regs j (Passing.regs k rs) (Passing.regs k rs') := by
  intro r
  unfold Passing.regs
  have := h r
  cases k r
  · exact this
  · generalize rs r = x at this ⊢; generalize rs' r = y at this ⊢
    cases this <;> first | exact .undef _ | exact .single _
  · generalize rs r = x at this ⊢; generalize rs' r = y at this ⊢
    cases this <;> first | exact .undef _ | exact .float _
  · rw [Kind.filter_lost]; exact .undef _

end Regs

/-! ## Memory -/

/-- The frames lie in the block `stk` of `size` bytes, from `low` upwards.
    Below `low` the block is free. -/
structure Room (ge : genv) (stk : Block) (size : Int) (j : Meminj) (m tm : Mem) (low : Int) : Prop where
  inj : Inject j m tm
  glob : ∃ bound, Pos.le bound stk ∧ GlobalsPreserved ge j bound
  above : ∀ b d o k p, j b = some (stk,d) → Mem.perm m b o k p → low ≤ o + d
  inside : ∀ o k p, Mem.perm tm stk o k p → 0 ≤ o ∧ o < size
  free : ∀ o, 0 ≤ o → o < low → Mem.perm tm stk o .Cur .Freeable
  valid : Mem.valid_block tm stk

namespace Room
variable {ge : genv} {stk : Block} {size low : Int} {j j' : Meminj} {m m' tm tm' : Mem}

theorem globals (h : Room ge stk size j m tm low) : tm ⊨ globals ge j := by
  obtain ⟨b,le,g⟩ := h.glob
  exact ⟨b,Pos.le_trans le (Pos.lt_le h.valid),g⟩

theorem sym (h : Room ge stk size j m tm low) : ∀ id b, ge.symbols id = some b → j b = some (b,0) :=
  (globals_senv h.globals).symbols

/-- The address of a function does not move. -/
theorem fn (h : Room ge stk size j m tm low) {b : Block} {fd : Mach.Fundef}
    (e : Genv.find_funct_ptr ge b = some fd) : j b = some (b,0) := by
  obtain ⟨b₀,le,g⟩ := h.glob
  refine g.domain b ?_
  unfold Genv.find_funct_ptr at e
  split at e <;> try contradiction
  next e' => exact g.defs _ _ e'

/-- Writes keep permissions. -/
theorem write (h : Room ge stk size j m tm low) (i : Inject j m' tm')
    (a : m'.mem_access = m.mem_access) (ta : tm'.mem_access = tm.mem_access)
    (tn : tm'.nextblock = tm.nextblock) : Room ge stk size j m' tm' low := by
  have p : ∀ {b o k p}, Mem.perm m' b o k p ↔ Mem.perm m b o k p := by
    intro b o k p; simp only [Mem.perm,a]
  have tp : ∀ {b o k p}, Mem.perm tm' b o k p ↔ Mem.perm tm b o k p := by
    intro b o k p; simp only [Mem.perm,ta]
  refine ⟨i,h.glob,fun b d o k q map hp => h.above b d o k q map (p.mp hp),
    fun o k q hp => h.inside o k q (tp.mp hp),fun o a b => tp.mpr (h.free o a b),?_⟩
  have := h.valid
  unfold Mem.valid_block at this ⊢
  rwa [tn]

theorem _root_.LCC.ARM.Memory.storev_same {c : MemoryChunk} {m m' : Mem} {a v : Val}
    (s : Memory.storev cfg c m a v = some m') : m'.mem_access = m.mem_access ∧ m'.nextblock = m.nextblock := by
  cases a <;> try contradiction
  exact ⟨Memory.store_access s,Memory.store_nextblock s⟩

theorem storev (h : Room ge stk size j m tm low) {c : MemoryChunk} {a a' v v' : Val}
    (st : Memory.storev cfg c m a v = some m') (ha : Val.inject j a a') (hv : Val.inject j v v') :
    ∃ tm', Memory.storev cfg c tm a' v' = some tm' ∧ Room ge stk size j m' tm' low := by
  obtain ⟨tm',st',i⟩ := h.inj.storev st ha hv
  exact ⟨tm',st',h.write i (Memory.storev_same st).1 (Memory.storev_same st').1 (Memory.storev_same st').2⟩

theorem alloc (h : Room ge stk size j m tm low) {n : Int} {b : Block} (al : Mem.alloc m 0 n = (m',b))
    (nn : 0 ≤ n) (nl : 0 ≤ low - n) (le : low ≤ size) (sz : size ≤ I32.max_unsigned) (a8 : (8:Int) ∣ low - n) :
    ∃ j', Room ge stk size j' m' tm (low - n) ∧ inject_incr j j' ∧ j' b = some (stk,low - n) := by
  obtain ⟨j',i,up,new,same⟩ := h.inj.alloc_left_mapped al h.valid nl (by omega) (Int.le_refl 0) (by omega)
    (fun o k p hp => by have := h.inside o k p hp; omega)
    (fun o k p l r => Mem.perm_implies _ _ _ _ _ _ (Mem.perm_cur _ _ _ k _ (h.free _ (by omega) (by omega))) (.perm_F_any _))
    a8 (fun b d o k p map hp l r => by have := h.above b d o k p map hp; omega)
  refine ⟨j',⟨i,?_,?_,h.inside,fun o a b => h.free o a (by omega),h.valid⟩,up,new⟩
  · obtain ⟨bound,le,g⟩ := h.glob
    refine ⟨bound,le,fun x l => up _ _ _ (g.domain x l),fun x b' d map l => ?_,g.symbols,g.defs⟩
    by_cases e : x = b
    · subst e; rw [new] at map; cases map
      exact absurd (Pos.lt_le_trans l le) (Pos.lt_irrefl _)
    · rw [same x e] at map; exact g.image x b' d map l
  · intro x d o k p map hp
    by_cases e : x = b
    · subst e; rw [new] at map; cases map
      have := Mem.perm_alloc_3 _ _ _ _ _ al o k p hp
      omega
    · rw [same x e] at map
      have := h.above x d o k p map (Mem.perm_alloc_4 _ _ _ _ _ al x o k p hp e)
      omega

/-- The frame of a function that returns becomes free space. -/
theorem release (h : Room ge stk size j m tm low) {n : Int} {b : Block} (fr : Mem.free m b 0 n = some m')
    (map : j b = some (stk,low)) (bound : ∀ o k p, Mem.perm m b o k p → 0 ≤ o ∧ o < n) :
    Room ge stk size j m' tm (low + n) := by
  have own := Mem.free_range_perm _ _ _ _ _ fr
  refine ⟨h.inj.free_left fr,h.glob,?_,h.inside,?_,h.valid⟩
  · intro x d o k p mx hp
    have old := Mem.perm_free_3 _ _ _ _ _ fr x o k p hp
    have := h.above x d o k p mx old
    by_cases e : x = b
    · subst e; rw [map] at mx; cases mx
      have r := bound o k p old
      exact absurd hp (Mem.perm_free_2 _ _ _ _ _ fr o k p r)
    · apply Int.not_lt.mp
      intro l
      have q := own (o + d - low) (by omega)
      rcases h.inj.no_overlap e mx map
          (Mem.perm_implies _ _ _ _ _ _ (Mem.perm_max _ _ _ k _ old) (.perm_any_N _))
          (Mem.perm_implies _ _ _ _ _ _ (Mem.perm_max _ _ _ _ _ q) (.perm_any_N _)) with z|z
      · exact z rfl
      · omega
  · intro o a l
    by_cases e : o < low
    · exact h.free o a e
    · have := h.inj.perm map (own (o - low) (by omega))
      rwa [Int.sub_add_cancel] at this

theorem external (h : Room ge stk size j m tm low) (E : ExternalInjects ext) {ef : ExternalFunction}
    {args targs : List Val} {t : Trace} {v : Val} (call : ext ef ge.toSenv args m t v m')
    (ha : Val.inject_list j args targs) :
    ∃ j' v' tm', ext ef ge.toSenv targs tm t v' tm' ∧ Val.inject j' v v' ∧ inject_incr j j' ∧
      Room ge stk size j' m' tm' low := by
  obtain ⟨j',v',tm',call',hv,i,u,up,s⟩ := E.inject (globals_senv h.globals) call h.inj ha
  have old : ∀ {b d}, j' b = some (stk,d) → j b = some (stk,d) := by
    intro b d map
    cases e : j b with
    | some q => obtain ⟨x,y⟩ := q; rw [up _ _ _ e] at map; exact map
    | none => exact absurd h.valid (s b stk d e map).2
  refine ⟨j',v',tm',call',hv,up,i,?_,?_,?_,?_,Mem.valid_block_unchanged_on u h.valid⟩
  · obtain ⟨bound,le,g⟩ := h.glob
    refine ⟨bound,le,fun x l => up _ _ _ (g.domain x l),fun x b' d map l => ?_,g.symbols,g.defs⟩
    cases e : j x with
    | some q => obtain ⟨y,z⟩ := q; rw [up _ _ _ e] at map; cases map; exact g.image x b' d e l
    | none =>
      exact absurd (Pos.lt_trans (Pos.lt_le_trans l le) h.valid) (s x b' d e map).2
  · intro b d o k p map hp
    have map := old map
    exact h.above b d o _ p map (E.max_perm call b o p (h.inj.valid map).1 (Mem.perm_max _ _ _ k _ hp))
  · intro o k p hp
    exact h.inside o _ p (E.max_perm call' stk o p h.valid (Mem.perm_max _ _ _ k _ hp))
  · intro o a l
    refine Mem.perm_unchanged_on u ?_ (h.free o a l)
    intro b d map hp
    have := h.above b d (o - d) _ _ map hp
    omega

end Room
/-! ## Stacks -/

theorem repr_add (a b : Int) : I32.add (I32.repr a) (I32.repr b) = I32.repr (a+b) :=
  (BitVec.ofInt_add a b).symm

/-- `low` is the address of the first frame of `cs`, and the function that
    returns to `cs` has the signature `sg`. -/
inductive Stk (cfg : Config) (ge : genv) (e stk : Block) (size : Int) (j : Meminj) (m : Mem) :
    List Stackframe → Flat.Stack → Int → Signature → Prop where
  | nil {sg} (map : j e = some (stk,size)) (direct : Asmexpand.resultCopies cfg sg = []) :
      Stk cfg ge e stk size j m [] (.base (.Vptr stk (I32.repr size))) size sg
  | cons {cs s fb f b low c ofs sg sg₀}
      (find : Genv.find_funct_ptr ge fb = some (.Internal f)) (code : c <:+ f.fn_code)
      (map : j b = some (stk,low)) (bound : ∀ o k p, Mem.perm m b o k p → 0 ≤ o ∧ o < f.fn_stacksize)
      (same : Asmexpand.resultCopies cfg sg = Asmexpand.resultCopies cfg sg₀)
      (rest : Stk cfg ge e stk size j m cs s (low + f.fn_stacksize) f.fn_sig) :
      Stk cfg ge e stk size j m (.Stackframe fb (.Vptr b I32.zero) (.Vptr fb ofs) c :: cs)
        (.frame fb (.Vptr stk (I32.repr low)) (.Vptr fb ofs) sg₀ c s) low sg

namespace Stk
variable {ge : genv} {e stk : Block} {size low : Int} {j j' : Meminj} {m m' : Mem}
  {cs : List Stackframe} {s : Flat.Stack} {sg sg' : Signature}

theorem trans (h : Stk cfg ge e stk size j m cs s low sg)
    (eq : Asmexpand.resultCopies cfg sg' = Asmexpand.resultCopies cfg sg) :
    Stk cfg ge e stk size j m cs s low sg' := by
  cases h with
  | nil map direct => exact .nil map (eq.trans direct)
  | cons find code map bound same rest => exact .cons find code map bound (eq.trans same) rest

/-- Later memories do not give new permissions to a block that exists. -/
theorem mono (h : Stk cfg ge e stk size j m cs s low sg) (up : inject_incr j j')
    (valid : ∀ b b' d, j b = some (b',d) → Mem.valid_block m b)
    (less : ∀ b o k p, Mem.valid_block m b → Mem.perm m' b o k p → ∃ k', Mem.perm m b o k' p) :
    Stk cfg ge e stk size j' m' cs s low sg := by
  induction h with
  | nil map direct => exact .nil (up _ _ _ map) direct
  | cons find code map bound same rest ih =>
    refine .cons find code (up _ _ _ map) (fun o k p hp => ?_) same ih
    obtain ⟨k',hp⟩ := less _ o k p (valid _ _ _ map) hp
    exact bound o k' p hp

theorem used (h : Stk cfg ge e stk size j m cs s low sg) : low = size - OneStack.used ge cs := by
  induction h with
  | nil => simp [OneStack.used]
  | cons find _ _ _ _ _ ih => simp only [OneStack.used,frameSize,find]; omega

theorem range (h : Stk cfg ge e stk size j m cs s low sg)
    (F : ∀ b f, Genv.find_funct_ptr ge b = some (.Internal f) → checkFunction cfg f = true) (a8 : (8:Int) ∣ size) :
    low ≤ size ∧ (8:Int) ∣ low := by
  induction h with
  | nil => exact ⟨Int.le_refl _,a8⟩
  | cons find _ _ _ _ _ ih =>
    have ok := F _ _ find
    simp only [checkFunction,Bool.and_eq_true,decide_eq_true_eq] at ok
    omega

theorem sp (h : Stk cfg ge e stk size j m cs s low sg) (p : Mach.Program) (he : endBlock cfg p = e) :
    ∃ b, @parent_sp (host cfg p) cs = .Vptr b I32.zero ∧ s.sp = .Vptr stk (I32.repr low) ∧
      j b = some (stk,low) := by
  cases h with
  | nil map direct => exact ⟨e,by rw [← he]; rfl,rfl,map⟩
  | cons _ _ map => exact ⟨_,rfl,rfl,map⟩

theorem ra (h : Stk cfg ge e stk size j m cs s low sg) (r : Room ge stk size j m tm low') :
    s.ra = parent_ra cs ∧ Val.inject j (parent_ra cs) (parent_ra cs) ∧ parent_ra cs ≠ .Vundef := by
  cases h with
  | nil => exact ⟨rfl,.int _,nofun⟩
  | cons find =>
    refine ⟨rfl,.ptr _ _ _ _ 0 (r.fn find) ?_,nofun⟩
    exact (I32.add_zero _).symm

end Stk

/-! ## States -/

/-- What does not change during a run. -/
structure World (cfg : Config) (p : Mach.Program) (size : Int) : Prop where
  small : size ≤ I32.max_unsigned
  align : (8:Int) ∣ size
  checked : ∀ b f, Genv.find_funct_ptr (Genv.globalenv p) b = some (.Internal f) → checkFunction cfg f = true

inductive Match (cfg : Config) (ge : genv) (e stk : Block) (size : Int) : Mach.State → Flat.State → Prop where
  | state {j cs s fb f b low c rs rs' m m'} (find : Genv.find_funct_ptr ge fb = some (.Internal f))
      (code : c <:+ f.fn_code) (map : j b = some (stk,low))
      (bound : ∀ o k p, Mem.perm m b o k p → 0 ≤ o ∧ o < f.fn_stacksize)
      (stack : Stk cfg ge e stk size j m cs s (low + f.fn_stacksize) f.fn_sig)
      (room : Room ge stk size j m m' low) (regs : Regs j rs rs') :
      Match cfg ge e stk size (.State cs fb (.Vptr b I32.zero) c rs m) (.State s fb (.Vptr stk (I32.repr low)) c rs' m')
  | call {j cs s fb fd low rs rs' m m'} (find : Genv.find_funct_ptr ge fb = some fd)
      (stack : Stk cfg ge e stk size j m cs s low (funsig fd))
      (room : Room ge stk size j m m' low) (regs : Regs j rs rs') :
      Match cfg ge e stk size (.Callstate cs fb rs m) (.Call s fb rs' m')
  | ret {j cs s sg low rs rs' m m'} (stack : Stk cfg ge e stk size j m cs s low sg)
      (room : Room ge stk size j m m' low) (regs : Regs j rs (Flat.cross (Asmexpand.resultCopies cfg sg) rs')) :
      Match cfg ge e stk size (.Returnstate cs rs m) (.Return s sg rs' m')

theorem mapM_inject {A : Type} {j : Meminj} {f g : A → Option Val} : ∀ {l : List A} {vs : List Val},
    (∀ a ∈ l, ∀ v, f a = some v → ∃ w, g a = some w ∧ Val.inject j v w) → l.mapM f = some vs →
    ∃ ws, l.mapM g = some ws ∧ Val.inject_list j vs ws
  | [], _, _, h => by cases h; exact ⟨_,rfl,.nil⟩
  | a :: l, vs, one, h => by
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨v,hv,vs',hvs,rfl⟩ := h
    obtain ⟨w,hw,iw⟩ := one a List.mem_cons_self v hv
    obtain ⟨ws,hws,iws⟩ := mapM_inject (fun a m => one a (List.mem_cons_of_mem _ m)) hvs
    exact ⟨w :: ws,by simp [hw,hws],.cons iw iws⟩

section Steps
variable {p : Mach.Program} {ra : Function → Code → Ptrofs → Prop} {ge : genv} {stk : Block} {size : Int}

/-- The stack pointer of the caller, as the current function loads it. -/
theorem link {e : Block} (he : endBlock cfg p = e) {j : Meminj} {m m' : Mem} {cs : List Stackframe}
    {s : Flat.Stack} {low low' : Int} {sg : Signature} {b : Block} {o : Ptrofs} (stack : Stk cfg ge e stk size j m cs s low sg)
    (room : Room ge stk size j m m' low') (map : j b = some (stk,low'))
    (h : load_stack cfg m (.Vptr b I32.zero) Tptr o = some (@parent_sp (host cfg p) cs)) :
    load_stack cfg m' (.Vptr stk (I32.repr low')) Tptr o = some s.sp ∧
      Val.inject j (@parent_sp (host cfg p) cs) s.sp := by
  obtain ⟨b',e₁,e₂,map'⟩ := stack.sp p he
  have i : Val.inject j (@parent_sp (host cfg p) cs) s.sp := by
    rw [e₁,e₂]; exact .ptr _ _ _ _ _ map' (I32.add_zero_l _).symm
  have isp : Val.inject j (.Vptr b I32.zero) (.Vptr stk (I32.repr low')) := .ptr _ _ _ _ _ map (I32.add_zero_l _).symm
  obtain ⟨v,ld,iv⟩ := room.inj.loadv h (isp.offset o)
  rw [iv.unique i (by rw [e₁]; exact nofun)] at ld
  exact ⟨ld,i⟩

theorem back {e : Block} {j : Meminj} {m m' : Mem} {cs : List Stackframe}
    {s : Flat.Stack} {low low' : Int} {sg : Signature} {b : Block} {o : Ptrofs} (stack : Stk cfg ge e stk size j m cs s low sg)
    (room : Room ge stk size j m m' low') (map : j b = some (stk,low'))
    (h : load_stack cfg m (.Vptr b I32.zero) Tptr o = some (parent_ra cs)) :
    load_stack cfg m' (.Vptr stk (I32.repr low')) Tptr o = some s.ra := by
  obtain ⟨e₁,i,n⟩ := stack.ra room
  have isp : Val.inject j (.Vptr b I32.zero) (.Vptr stk (I32.repr low')) := .ptr _ _ _ _ _ map (I32.add_zero_l _).symm
  obtain ⟨v,ld,iv⟩ := room.inj.loadv h (isp.offset o)
  rw [iv.unique i n] at ld
  rw [e₁]
  exact ld

theorem plain_step {e : Block} (he : endBlock cfg p = e) {cs : List Stackframe} {fb b : Block}
    {i : Instruction} {c : Code} {rs : regset} {m : Mem} {t : Trace} {s' : Mach.State} (hp : Flat.plain i = true)
    (st : @Step (host cfg p) cfg ext ra ge (.State cs fb (.Vptr b I32.zero) (i :: c) rs m) t s')
    {q : Flat.State} (h : Match cfg ge e stk size (.State cs fb (.Vptr b I32.zero) (i :: c) rs m) q) :
    ∃ q', Flat.Step cfg ext ra ge q t q' ∧ Match cfg ge e stk size s' q' := by
  cases h with | @state j _ s _ f _ low _ _ rs' _ m' find code map bound stack room regs =>
  have isp : Val.inject j (.Vptr b I32.zero) (.Vptr stk (I32.repr low)) := .ptr _ _ _ _ _ map (I32.add_zero_l _).symm
  have next : c <:+ f.fn_code := (List.suffix_cons i c).trans code
  have jump : ∀ {l : Pos} {g : Function} {c' : Code}, Genv.find_funct_ptr ge fb = some (.Internal g) →
      Mach.find_label l g.fn_code = some c' → c' <:+ f.fn_code := by
    intro l g c' hg hl
    rw [find] at hg; cases hg
    exact find_label_tail _ _ _ hl
  have store : ∀ {m₁ : Mem} {c a v}, Memory.storev cfg c m a v = some m₁ →
      (∀ o k p, Mem.perm m₁ b o k p → 0 ≤ o ∧ o < f.fn_stacksize) ∧
      Stk cfg ge e stk size j m₁ cs s (low + f.fn_stacksize) f.fn_sig := by
    intro m₁ c a v st
    have less : ∀ {b o k p}, Mem.perm m₁ b o k p → Mem.perm m b o k p := by
      intro b o k p hp; simpa only [Mem.perm,(Memory.storev_same st).1] using hp
    exact ⟨fun o k p hp => bound o k p (less hp),
      stack.mono (fun _ _ _ h => h) (fun _ _ _ map => (room.inj.valid map).1) fun _ _ k _ _ hp => ⟨k,less hp⟩⟩
  cases st with
  | exec_Mlabel =>
    exact ⟨_,.plain hp fun _ _ => .exec_Mlabel _ _ _ _ _ _ _,.state find next map bound stack room regs⟩
  | exec_Mgetstack _ _ _ ofs ty dst _ _ _ v hl =>
    obtain ⟨w,ld,iw⟩ := room.inj.loadv hl (isp.offset ofs)
    exact ⟨_,.plain hp fun _ _ => .exec_Mgetstack _ _ _ _ _ _ _ _ _ w ld,
      .state find next map bound stack room (regs.set iw _)⟩
  | exec_Msetstack _ _ _ src ofs ty _ _ _ m₁ _ hs hrs =>
    rw [hrs]
    obtain ⟨tm,st,room'⟩ := room.storev hs (isp.offset ofs) (regs src)
    exact ⟨_,.plain hp fun _ _ => .exec_Msetstack _ _ _ _ _ _ _ _ _ tm _ st rfl,
      .state find next map (store hs).1 (store hs).2 room' (regs.undef _)⟩
  | exec_Mgetparam _ _ g _ ofs ty dst _ _ _ v _ hf hk hl hrs =>
    subst hrs
    obtain ⟨lk,ip⟩ := link he stack room map hk
    obtain ⟨w,ld,iw⟩ := room.inj.loadv hl (ip.offset ofs)
    exact ⟨_,.plain hp fun below eq => .exec_Mgetparam _ _ g _ _ _ _ _ _ _ w _ hf (by rw [eq]; exact lk)
      (by rw [eq]; exact ld) rfl,.state find next map bound stack room ((regs.set (.undef _) _).set iw _)⟩
  | exec_Mop _ _ _ op args res _ _ _ v _ ev hrs =>
    subst hrs
    obtain ⟨w,ev',iw⟩ := eval_operation_inject room.sym room.inj isp (regs.list args) ev
    exact ⟨_,.plain hp fun _ _ => .exec_Mop _ _ _ _ _ _ _ _ _ w _ ev' rfl,
      .state find next map bound stack room ((regs.undef _).set iw _)⟩
  | exec_Mload _ _ _ chunk addr args dst _ _ _ a v _ ha hl hrs =>
    subst hrs
    obtain ⟨a',ha',ia⟩ := eval_addressing_inject isp (regs.list args) ha
    obtain ⟨w,ld,iw⟩ := room.inj.loadv hl ia
    exact ⟨_,.plain hp fun _ _ => .exec_Mload _ _ _ _ _ _ _ _ _ _ a' w _ ha' ld rfl,
      .state find next map bound stack room ((regs.undef _).set iw _)⟩
  | exec_Mstore _ _ _ chunk addr args src _ _ _ m₁ a _ ha hs hrs =>
    rw [hrs]
    obtain ⟨a',ha',ia⟩ := eval_addressing_inject isp (regs.list args) ha
    obtain ⟨tm,st,room'⟩ := room.storev hs ia (regs src)
    exact ⟨_,.plain hp fun _ _ => .exec_Mstore _ _ _ _ _ _ _ _ _ _ tm a' _ ha' st rfl,
      .state find next map (store hs).1 (store hs).2 room' (regs.undef _)⟩
  | exec_Mgoto _ _ g _ lbl _ _ _ c' hf hl =>
    exact ⟨_,.plain hp fun _ _ => .exec_Mgoto _ _ g _ _ _ _ _ c' hf hl,
      .state find (jump hf hl) map bound stack room regs⟩
  | exec_Mcond_true _ _ g _ cond args lbl _ _ _ c' _ ev hf hl hrs =>
    rw [hrs]
    exact ⟨_,.plain hp fun _ _ => .exec_Mcond_true _ _ g _ _ _ _ _ _ _ c' _
      (eval_condition_inject room.inj (regs.list args) ev) hf hl rfl,
      .state find (jump hf hl) map bound stack room (regs.undef _)⟩
  | exec_Mcond_false _ _ _ cond args lbl _ _ _ _ ev hrs =>
    rw [hrs]
    exact ⟨_,.plain hp fun _ _ => .exec_Mcond_false _ _ _ _ _ _ _ _ _ _
      (eval_condition_inject room.inj (regs.list args) ev) rfl,
      .state find next map bound stack room (regs.undef _)⟩
  | exec_Mjumptable _ _ g _ arg table _ _ _ n lbl c' _ ha hn hf hl hrs =>
    rw [hrs]
    have := regs arg
    rw [ha] at this
    have ha' : rs' arg = .Vint n := by generalize rs' arg = x at this; cases this; rfl
    exact ⟨_,.plain hp fun _ _ => .exec_Mjumptable _ _ g _ _ _ _ _ _ n lbl c' _ ha' hn hf hl rfl,
      .state find (jump hf hl) map bound stack room (regs.undef _)⟩
  | _ => cases hp

theorem find_function {j : Meminj} {ge : genv} {ros : Sum Mreg Ident} {rs rs' : regset} {f : Block}
    (regs : Regs j rs rs') (fn : j f = some (f,0)) (h : find_function_ptr ge ros rs = some f) :
    find_function_ptr ge ros rs' = some f := by
  cases ros with
  | inr id => exact h
  | inl r =>
    simp only [find_function_ptr] at h ⊢
    have := regs r
    generalize rs r = x at this h
    generalize rs' r = y at this ⊢
    cases x <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    next z =>
    cases h
    cases this with | ptr _ _ _ _ _ map shift =>
    rw [fn] at map; cases map
    rw [shift,show I32.repr 0 = I32.zero from rfl,I32.add_zero]
    simp only [z,if_true]

theorem clears_iff {sg : Signature} {ros : Sum Mreg Ident} (h : clears cfg sg ros = true) : Flat.clear sg cfg ros := by
  cases ros with
  | inr => trivial
  | inl r => intro a m; simpa using List.all_eq_true.mp h a m

theorem external_args {j : Meminj} {m m' : Mem} {rs rs' : regset} {sp sp' : Val} {sg : Signature} {vs : List Val}
    (i : Inject j m m') (regs : Regs j rs rs') (isp : Val.inject j sp sp')
    (h : extcall_arguments cfg rs m sp sg = some vs) :
    ∃ ws, extcall_arguments cfg rs' m' sp' sg = some ws ∧ Val.inject_list j vs ws := by
  have one : ∀ l v, extcall_arg cfg rs m sp l = some v → ∃ w, extcall_arg cfg rs' m' sp' l = some w ∧ Val.inject j v w := by
    intro l v h
    cases l with
    | R r => cases h; exact ⟨_,rfl,regs r⟩
    | S sl ofs ty =>
      cases sl <;> try contradiction
      exact i.loadv h (isp.offset _)
  refine mapM_inject (fun a _ v h => ?_) h
  cases a with
  | One l => exact one l v h
  | Twolong hi lo =>
    simp only [extcall_arg_pair,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨x,hx,y,hy,rfl⟩ := h
    obtain ⟨x',hx',ix⟩ := one _ _ hx
    obtain ⟨y',hy',iy⟩ := one _ _ hy
    exact ⟨_,by simp [extcall_arg_pair,hx',hy'],ix.longofwords iy⟩

theorem step {e : Block} (he : endBlock cfg p = e) (E : ExternalInjects ext) (small : size ≤ I32.max_unsigned)
    (align : (8:Int) ∣ size)
    (F : ∀ b f, Genv.find_funct_ptr ge b = some (.Internal f) → checkFunction cfg f = true)
    {s : Mach.State} {t : Trace} {s' : Mach.State} (st : @Step (host cfg p) cfg ext ra ge s t s')
    (fits : depth ge s' ≤ size) {q : Flat.State} (h : Match cfg ge e stk size s q) :
    ∃ q', Flat.Step cfg ext ra ge q t q' ∧ Match cfg ge e stk size s' q' := by
  have plain : ∀ {cs fb sp i c rs m}, s = .State cs fb sp (i :: c) rs m → Flat.plain i = true →
      ∃ q', Flat.Step cfg ext ra ge q t q' ∧ Match cfg ge e stk size s' q' := by
    intro cs fb sp i c rs m eq hp
    subst eq
    have : ∃ b, sp = .Vptr b I32.zero := by cases h; exact ⟨_,rfl⟩
    obtain ⟨b,rfl⟩ := this
    exact plain_step he hp st h
  cases st with
  | exec_Mcall cs fb sp sg ros c rs m f f' o hsig hfind hfun hra =>
    cases h with | @state j _ s _ f₀ b low _ _ rs' _ m' find code map bound stack room regs =>
    rw [find] at hfun; cases hfun
    obtain ⟨fd,hfd,sig⟩ := hsig rfl
    have ok := F _ _ find
    simp only [checkFunction,Bool.and_eq_true] at ok
    have ok := List.all_eq_true.mp ok.1.1.1 _ (code.subset List.mem_cons_self)
    exact ⟨_,.call (find_function regs (room.fn hfd) hfind) find (fun fd' h => by rw [hfd] at h; cases h; exact sig)
      (clears_iff ok) hra,.call hfd (.cons find ((List.suffix_cons _ c).trans code) map bound (by rw [sig]) stack) room regs⟩
  | exec_Mtailcall cs fb b o sg ros c rs m f f' m₁ hsig hfind hfun hk hr free =>
    cases h with | @state j _ s _ f₀ _ low _ _ rs' _ m' find code map bound stack room regs =>
    rw [find] at hfun; cases hfun
    obtain ⟨fd,hfd,sig⟩ := hsig rfl
    have ok := F _ _ find
    simp only [checkFunction,Bool.and_eq_true] at ok
    have ok := List.all_eq_true.mp ok.1.1.1 _ (code.subset List.mem_cons_self)
    simp only [checkInstr,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine ⟨_,.tailcall (find_function regs (room.fn hfd) hfind) find (fun fd' h => by rw [hfd] at h; cases h; exact sig)
      (clears_iff ok.1) (link he stack room map hk).1 (back stack room map hr),.call hfd ?_ (room.release free map bound) regs⟩
    exact (stack.trans (by rw [sig]; exact ok.2)).mono (fun _ _ _ h => h) (fun _ _ _ map => (room.inj.valid map).1)
      fun b o k p _ hp => ⟨k,Mem.perm_free_3 _ _ _ _ _ free b o k p hp⟩
  | exec_Mbuiltin cs fb sp rs m ef args res c vargs t v _ m₁ ha call hrs =>
    rw [hrs]
    cases h with | @state j _ s _ f₀ b low _ _ rs' _ m' find code map bound stack room regs =>
    have ok := F _ _ find
    simp only [checkFunction,Bool.and_eq_true] at ok
    have ok := List.all_eq_true.mp ok.1.1.1 _ (code.subset List.mem_cons_self)
    have isp : Val.inject j (.Vptr b I32.zero) (.Vptr stk (I32.repr low)) := .ptr _ _ _ _ _ map (I32.add_zero_l _).symm
    obtain ⟨ws,ha',iw⟩ := mapM_inject (fun a _ v h => eval_builtin_arg_inject room.sym room.inj isp (fun r _ => regs r) h) ha
    obtain ⟨j',v',m₁',call',iv,up,room'⟩ := room.external E call iw
    have less : ∀ b o k p, Mem.valid_block m b → Mem.perm m₁ b o k p → ∃ k', Mem.perm m b o k' p :=
      fun b o k p val hp => ⟨.Max,E.max_perm call b o p val (Mem.perm_max _ _ _ k _ hp)⟩
    refine ⟨_,.builtin ok ha' call',.state find ((List.suffix_cons _ c).trans code) (up _ _ _ map) (fun o k p hp => ?_)
      (stack.mono up (fun _ _ _ map => (room.inj.valid map).1) less) room' (((regs.incr up).undef _).res res iv)⟩
    obtain ⟨k',hp⟩ := less b o k p (room.inj.valid map).1 hp
    exact bound o k' p hp
  | exec_Mreturn cs fb b o c rs m f m₁ hfun hk hr free =>
    cases h with | @state j _ s _ f₀ _ low _ _ rs' _ m' find code map bound stack room regs =>
    rw [find] at hfun; cases hfun
    exact ⟨_,.ret find (link he stack room map hk).1 (back stack room map hr),
      .ret (stack.mono (fun _ _ _ h => h) (fun _ _ _ map => (room.inj.valid map).1)
        fun b o k p _ hp => ⟨k,Mem.perm_free_3 _ _ _ _ _ free b o k p hp⟩) (room.release free map bound) (regs.filter _)⟩
  | exec_function_internal cs fb rs m f m₁ m₂ m₃ b _ hfun al hk hr hrs =>
    rw [hrs]
    cases h with | @call j _ s _ fd low _ rs' _ m' find stack room regs =>
    rw [find] at hfun; cases hfun
    have ok := F _ _ find
    simp only [checkFunction,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at ok
    obtain ⟨⟨⟨_,nn⟩,a8⟩,fixed⟩ := ok
    obtain ⟨le,l8⟩ := stack.range F align
    have lu := stack.used
    simp only [depth,frameSize,find] at fits
    obtain ⟨j',room₁,up,map⟩ := room.alloc al nn (by omega) le small (by omega)
    have stack₁ : Stk cfg ge e stk size j' m₁ cs s (low - f.fn_stacksize + f.fn_stacksize) f.fn_sig := by
      rw [Int.sub_add_cancel]
      refine stack.mono up (fun _ _ _ map => (room.inj.valid map).1) fun x o k p val hp => ⟨k,?_⟩
      exact Mem.perm_alloc_4 _ _ _ _ _ al x o k p hp (Mem.valid_not_valid_diff m x b val (Mem.fresh_block_alloc _ _ _ _ _ al))
    obtain ⟨b',e₁,e₂,map'⟩ := stack₁.sp p he
    obtain ⟨r₁,ir,_⟩ := stack₁.ra room₁
    have isp : Val.inject j' (.Vptr b I32.zero) (.Vptr stk (I32.repr (low - f.fn_stacksize))) :=
      .ptr _ _ _ _ _ map (I32.add_zero_l _).symm
    have ip : Val.inject j' (@parent_sp (host cfg p) cs) s.sp := by
      rw [e₁,e₂]; exact .ptr _ _ _ _ _ map' (I32.add_zero_l _).symm
    obtain ⟨m₂',hk',room₂⟩ := room₁.storev hk (isp.offset _) ip
    obtain ⟨m₃',hr',room₃⟩ := room₂.storev hr (isp.offset _) (v' := s.ra) (by rw [r₁]; exact ir)
    have less : ∀ {b o k p}, Mem.perm m₃ b o k p → Mem.perm m₁ b o k p := by
      intro b o k p hp
      simpa only [Mem.perm,(Memory.storev_same hr).1,(Memory.storev_same hk).1] using hp
    refine ⟨_,.enter find fixed ?_ hk' hr',.state find (List.suffix_refl _) map
      (fun o k p hp => Mem.perm_alloc_3 _ _ _ _ _ al o k p (less hp))
      (stack₁.mono (fun _ _ _ h => h) (fun _ _ _ map => (room₁.inj.valid map).1) fun _ _ k _ _ hp => ⟨k,less hp⟩)
      room₃ (((regs.incr up).filter _).undef _)⟩
    rw [e₂,Int.sub_add_cancel]
    simp only [Val.offset_ptr,repr_add]
    rfl
  | exec_function_external cs fb rs m t _ ef args v m₁ hfun ha call hrs =>
    rw [hrs]
    cases h with | @call j _ s _ fd low _ rs' _ m' find stack room regs =>
    rw [find] at hfun; cases hfun
    obtain ⟨b',e₁,e₂,map'⟩ := stack.sp p he
    have ip : Val.inject j (@parent_sp (host cfg p) cs) s.sp := by
      rw [e₁,e₂]; exact .ptr _ _ _ _ _ map' (I32.add_zero_l _).symm
    have regs₁ : Regs j (Flat.cross (Asmexpand.argumentCopies cfg (ef_sig ef)) rs)
      (Flat.cross (Asmexpand.argumentCopies cfg (ef_sig ef)) rs') := regs.filter _
    obtain ⟨ws,ha',iw⟩ := external_args room.inj regs₁ ip ha
    obtain ⟨j',v',m₁',call',iv,up,room'⟩ := room.external E call iw
    exact ⟨_,.external find rfl ha' call',.ret (sg := ef_sig ef)
      (stack.mono up (fun _ _ _ map => (room.inj.valid map).1)
        fun b o k p val hp => ⟨.Max,E.max_perm call b o p val (Mem.perm_max _ _ _ k _ hp)⟩)
      room' (((regs₁.incr up).caller.pair _ iv).filter _)⟩
  | exec_return cs fb sp r c rs m =>
    cases h with | ret stack room regs =>
    cases stack with | cons find code map bound same rest =>
    exact ⟨_,.resume same,.state find code map bound rest room (same ▸ regs)⟩
  | _ => exact plain rfl rfl

end Steps

/-! ## Programs -/

theorem initial {p : Mach.Program} (ok : checkProgram cfg p = true) (nn : 0 ≤ size) (small : size ≤ I32.max_unsigned)
    (align : (8:Int) ∣ size) {s : Mach.State} (h : @InitialState (host cfg p) cfg p s) :
    ∃ q stk, Flat.Initial cfg size p q ∧ Match cfg (Genv.globalenv p) (endBlock cfg p) stk size s q := by
  cases h with | initial_state_intro fb m₀ hm hs =>
  simp only [checkProgram,Bool.and_eq_true,checkMain,hs,Option.bind_some] at ok
  obtain ⟨ok,_⟩ := ok
  split at ok <;> try contradiction
  next fd hf =>
  have he : endBlock cfg p = m₀.nextblock := by simp only [endBlock,hm]
  cases h₁ : Mem.alloc m₀ 0 0 with | mk m e =>
  cases h₂ : Mem.alloc m₀ 0 size with | mk m' stk =>
  have be : e = m₀.nextblock := Mem.alloc_result _ _ _ _ _ h₁
  have bs : stk = m₀.nextblock := Mem.alloc_result _ _ _ _ _ h₂
  have boot : @Host.boot (host cfg p) m₀ = m := by 
    show (if true = true then (Mem.alloc m₀ 0 0).1 else m₀) = m
    rw [if_pos rfl,h₁]
  have flat : ∀ {x b d}, Mem.flat_inj m₀.nextblock x = some (b,d) → Pos.lt b stk ∧ b = x := by
    intro x b d h
    unfold Mem.flat_inj at h
    split at h
    · cases h; rw [bs]; exact ⟨‹_›,rfl⟩
    · contradiction
  obtain ⟨j,i,up,new,same⟩ := ((Genv.init_mem_inject hm).alloc_right h₂).alloc_left_mapped h₁
    (Mem.valid_new_block _ _ _ _ _ h₂) nn small (Int.le_refl 0) (by omega)
    (fun o k p hp => by have := Mem.perm_alloc_3 _ _ _ _ _ h₂ o k p hp; omega)
    (fun o k p l r => by omega) align (fun b d o k p map _ _ _ => by
      have := flat map; exact absurd this.1 (Pos.lt_irrefl _))
  refine ⟨_,stk,.intro hm h₂ hs,?_⟩
  rw [boot]
  refine .call hf (.nil (by rw [he,← be]; exact new) (of_decide_eq_true ok)) (j := j)
    ⟨i,?_,?_,fun o k p hp => Mem.perm_alloc_3 _ _ _ _ _ h₂ o k p hp,
      fun o a b => Mem.perm_alloc_2 _ _ _ _ _ h₂ o .Cur ⟨a,b⟩,Mem.valid_new_block _ _ _ _ _ h₂⟩ (fun _ => .undef _)
  · obtain ⟨bound,le,g⟩ := Genv.init_mem_globals hm
    refine ⟨bound,by rw [bs]; exact le,fun x l => up _ _ _ (g.domain x l),fun x b' d map l => ?_,g.symbols,g.defs⟩
    by_cases x' : x = e
    · subst x'; rw [new] at map; cases map
      rw [bs] at l
      exact absurd (Pos.lt_le_trans l le) (Pos.lt_irrefl _)
    · rw [same x x'] at map; exact g.image x b' d map l
  · intro x d o k q map hp
    by_cases x' : x = e
    · subst x'
      have := Mem.perm_alloc_3 _ _ _ _ _ h₁ o k q hp
      omega
    · rw [same x x'] at map
      exact absurd (flat map).1 (Pos.lt_irrefl _)

theorem inject_int {j : Meminj} {n : Int32} {v : Val} (h : Val.inject j (.Vint n) v) : v = .Vint n := by
  cases h; rfl

theorem final {ge : genv} {e stk : Block} {s : Mach.State} {q : Flat.State} {n : Int32}
    (h : Match cfg ge e stk size s q) (fin : FinalState cfg s n) : Flat.Final cfg q n := by
  cases fin with | final_state_intro rs m r n loc res =>
  cases h with | ret stack room regs =>
  cases stack with | nil _ direct =>
  have : r = .R0 := by
    have : loc_result cfg signature_main = .One .R0 := rfl
    rw [this] at loc; cases loc; rfl
  subst this
  refine .intro direct ?_
  have i := regs .R0
  rw [res,direct] at i
  change Val.inject _ _ ((Flat.border [] Mreg.R0).filter _) at i
  rw [show Flat.border [] Mreg.R0 = .any from rfl,Kind.filter_any] at i
  exact inject_int i

/-- Programs that pass the checks run in the same way with one stack block,
    if no run needs more than `size` bytes of stack. -/
theorem program_correct {ra : Function → Code → Ptrofs → Prop} {p : Mach.Program}
    (ok : checkProgram cfg p = true) (nn : 0 ≤ size) (small : size ≤ I32.max_unsigned) (align : (8:Int) ∣ size)
    (E : ExternalInjects ext) (fits : Fits cfg ext ra p size) :
    Smallstep.ForwardSimulation (semantics cfg ext ra p) (Flat.semantics cfg ext ra size p) := by
  have F : ∀ b f, Genv.find_funct_ptr (Genv.globalenv p) b = some (.Internal f) → checkFunction cfg f = true := by
    intro b f h
    simp only [checkProgram,Bool.and_eq_true] at ok
    exact Genv.funct_ptr_prop p (fun fd => ∀ f, fd = .Internal f → checkFunction cfg f = true)
      (fun id fd m f e => by subst e; exact List.all_eq_true.mp ok.2 _ m) h f rfl
  refine Smallstep.forward_simulation_step (L₁ := semantics cfg ext ra p) (L₂ := Flat.semantics cfg ext ra size p)
    (fun _ => rfl)
    (fun s q => (∃ s₀ t, (semantics cfg ext ra p).initial_state s₀ ∧ (semantics cfg ext ra p).Star s₀ t s) ∧
      ∃ stk, Match cfg (Genv.globalenv p) (endBlock cfg p) stk size s q) ?_ ?_ ?_
  · intro s init
    obtain ⟨q,stk,hq,m⟩ := initial ok nn small align init
    exact ⟨q,hq,⟨s,_,init,.refl _⟩,stk,m⟩
  · rintro s q n ⟨_,stk,m⟩ fin
    exact final m fin
  · rintro s t' s' st q ⟨⟨s₀,t₀,init,run⟩,stk,m⟩
    have run' := Smallstep.star_right _ run st rfl
    obtain ⟨t,hs,rfl⟩ := st
    obtain ⟨q',hq,m'⟩ := step rfl E small align F hs (fits _ _ _ init run') m
    exact ⟨q',⟨t,hq,rfl⟩,⟨s₀,_,init,run'⟩,stk,m'⟩

end LCC.ARM.OneStack
