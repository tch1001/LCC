/- External calls of ARM programs, after common/Events.v: volatile accesses,
   malloc and free, block copies, annotations and the known builtins have a
   definite meaning. The meaning of other external functions and of inline
   assembly is a parameter, as in CompCert.

   There are two additions to the definitions of CompCert.

   * An event names a global by its identifier. CompCert's symbol
     environments map different names to different blocks. The environments
     here are plain functions, so an event that a program emits requires that
     the block has only one name. Global environments satisfy this
     (`globalenv_names`).
   * A block copy does not cross the end of the 32-bit address space. -/
import LCC.ARM.Builtins
import LCC.ARM.ExternalProperties
import LCC.ARM.InjectionAlloc

namespace LCC.ARM

abbrev Sem := Senv → List Val → Mem → Trace → Val → Mem → Prop

/-- `Events.extcall_properties`, for the clauses used by the ARM backend. -/
structure SemOk (sem : Sem) (sg : Signature) : Prop where
  typed : ∀ {se args m t v m'}, sem se args m t v m' → v.has_type (proj_sig_res sg)
  single : ∀ {se args m t v m'}, sem se args m t v m' → t.length ≤ 1
  max_perm : ∀ {se args m t v m'}, sem se args m t v m' →
    ∀ b ofs p, Mem.valid_block m b → Mem.perm m' b ofs .Max p → Mem.perm m b ofs .Max p
  extend : ∀ {se args m t v m' targs tm}, sem se args m t v m' →
    ListForall2 Asmgen.Lessdef args targs → Asmgen.Extends m tm →
    ∃ tv tm', sem se targs tm t tv tm' ∧ Asmgen.Lessdef v tv ∧ Asmgen.Extends m' tm'
  inject : ∀ {se args m t v m' j tm targs}, Separation.SenvInject j se → sem se args m t v m' →
    Inject j m tm → Val.inject_list j args targs →
    ∃ j' tv tm', sem se targs tm t tv tm' ∧ Val.inject j' v tv ∧ Inject j' m' tm' ∧
      Mem.unchanged_on (loc_out_of_reach j m) tm tm' ∧ inject_incr j j' ∧ inject_separated j j' m tm
  receptive : ∀ {se args m t t' v m'}, sem se args m t v m' → MatchTraces se t t' →
    ∃ v' m'', sem se args m t' v' m''
  determinate : ∀ {se args m t₁ v₁ m₁ t₂ v₂ m₂}, sem se args m t₁ v₁ m₁ → sem se args m t₂ v₂ m₂ →
    MatchTraces se t₁ t₂ ∧ (t₁ = t₂ → v₁ = v₂ ∧ m₁ = m₂)

theorem ExternalOk.of {ext : ExternalCall} (h : ∀ ef, SemOk (ext ef) (ef_sig ef)) : ExternalOk ext where
  typed c := (h _).typed c
  injects := ⟨fun c => (h _).max_perm c,fun s c => (h _).inject s c⟩
  compatible _ _ _ _ _ _ _ _ _ c a m := (h _).extend c a m
  receptive c m := (h _).receptive c m
  determinate c d := (h _).determinate c d
  single c := (h _).single c

namespace Events
open Val

/-! ## Values in events -/

inductive EventvalMatch (se : Senv) : Eventval → Typ → Val → Prop where
  | int (i) : EventvalMatch se (.EVint i) .Tint (.Vint i)
  | long (i) : EventvalMatch se (.EVlong i) .Tlong (.Vlong i)
  | float (f) : EventvalMatch se (.EVfloat f) .Tfloat (.Vfloat f)
  | single (f) : EventvalMatch se (.EVsingle f) .Tsingle (.Vsingle f)
  | ptr (id b ofs) (pub : se.public_symbol id = true) (find : se.symbols id = some b) :
      EventvalMatch se (.EVptr_global id ofs) .Tint (.Vptr b ofs)

/-- `id` is the name of block `b`. -/
def Names (se : Senv) (id : Ident) (b : Block) : Prop :=
  se.symbols id = some b ∧ ∀ id', se.symbols id' = some b → id' = id

/-- The value is described by the event, and by no other. -/
def Shown (se : Senv) (ev : Eventval) (ty : Typ) (v : Val) : Prop :=
  EventvalMatch se ev ty v ∧ ∀ id ofs, ev = .EVptr_global id ofs → ∀ b, se.symbols id = some b → Names se id b

inductive ShownList (se : Senv) : List Eventval → List Typ → List Val → Prop where
  | nil : ShownList se [] [] []
  | cons {ev ty v evs tys vs} (h : Shown se ev ty v) (t : ShownList se evs tys vs) :
      ShownList se (ev :: evs) (ty :: tys) (v :: vs)

/-! ## The definite cases -/

inductive VolatileLoad (cfg : Config) (se : Senv) (c : MemoryChunk) (m : Mem) (b : Block) (ofs : Ptrofs) :
    Trace → Val → Prop where
  | vol {id ev v} (hv : se.volatile b = true) (name : Names se id b)
      (h : EventvalMatch se ev (type_of_chunk c) v) :
      VolatileLoad cfg se c m b ofs [.Event_vload c id ofs ev] (Val.load_result c v)
  | nonvol {v} (hv : se.volatile b = false) (h : Memory.loadv cfg c m (.Vptr b ofs) = some v) :
      VolatileLoad cfg se c m b ofs [] v

inductive VolatileStore (cfg : Config) (se : Senv) (c : MemoryChunk) (m : Mem) (b : Block) (ofs : Ptrofs)
    (v : Val) : Trace → Mem → Prop where
  | vol {id ev} (hv : se.volatile b = true) (name : Names se id b)
      (h : Shown se ev (type_of_chunk c) (Val.load_result c v)) :
      VolatileStore cfg se c m b ofs v [.Event_vstore c id ofs ev] m
  | nonvol {m'} (hv : se.volatile b = false) (h : Memory.storev cfg c m (.Vptr b ofs) v = some m') :
      VolatileStore cfg se c m b ofs v [] m'

inductive vload (cfg : Config) (c : MemoryChunk) : Sem where
  | intro {se m t v b ofs} (h : VolatileLoad cfg se c m b ofs t v) : vload cfg c se [.Vptr b ofs] m t v m

inductive vstore (cfg : Config) (c : MemoryChunk) : Sem where
  | intro {se m t v b ofs m'} (h : VolatileStore cfg se c m b ofs v t m') :
      vstore cfg c se [.Vptr b ofs,v] m t .Vundef m'

/-- A word in front of the block holds its size. -/
inductive malloc (cfg : Config) : Sem where
  | intro {se sz m m₁ b m₂} (ha : Mem.alloc m (-4) (I32.unsigned sz) = (m₁,b))
      (hs : Memory.store cfg .Mint32 m₁ b (-4) (.Vint sz) = some m₂) :
      malloc cfg se [.Vint sz] m [] (.Vptr b 0) m₂

inductive free (cfg : Config) : Sem where
  | ptr {se b lo sz m m'} (hl : Memory.load cfg .Mint32 m b (I32.unsigned lo - 4) = some (.Vint sz))
      (hf : Mem.free m b (I32.unsigned lo - 4) (I32.unsigned lo + I32.unsigned sz) = some m') :
      free cfg se [.Vptr b lo] m [] .Vundef m'
  | null {se m} : free cfg se [Vnullptr] m [] .Vundef m

/-- The copy does not cross the end of the address space. -/
inductive memcpy (sz al : Int) : Sem where
  | intro {se bdst odst bsrc osrc m bytes m'} (hal : al = 1 ∨ al = 2 ∨ al = 4 ∨ al = 8)
      (hsz : 0 ≤ sz) (halSz : al ∣ sz)
      (hsrc : 0 < sz → al ∣ I32.unsigned osrc ∧ I32.unsigned osrc + sz ≤ I32.modulus)
      (hdst : 0 < sz → al ∣ I32.unsigned odst ∧ I32.unsigned odst + sz ≤ I32.modulus)
      (hsep : bsrc ≠ bdst ∨ I32.unsigned osrc = I32.unsigned odst ∨
        I32.unsigned osrc + sz ≤ I32.unsigned odst ∨ I32.unsigned odst + sz ≤ I32.unsigned osrc)
      (hl : Mem.loadbytes m bsrc (I32.unsigned osrc) sz = some bytes)
      (hs : Mem.storebytes m bdst (I32.unsigned odst) bytes = some m') :
      memcpy sz al se [.Vptr bdst odst,.Vptr bsrc osrc] m [] .Vundef m'

inductive annot (text : String) (targs : List Typ) : Sem where
  | intro {se vs m evs} (h : ShownList se evs targs vs) :
      annot text targs se vs m [.Event_annot text evs] .Vundef m

inductive annotVal (text : String) (targ : Typ) : Sem where
  | intro {se v m ev} (h : Shown se ev targ v) :
      annotVal text targ se [v] m [.Event_annot text [ev]] v m

inductive debug : Sem where
  | intro {se vs m} : debug se vs m [] .Vundef m

inductive builtin (cfg : Config) (b : standard_builtin) : Sem where
  | intro {se vs v m} (h : Builtins.function cfg b vs = some v) : builtin cfg b se vs m [] v m

/-! ## Properties of values in events -/

variable {se : Senv} {ev ev' : Eventval} {ty : Typ} {v v' : Val} {cfg : Config} {j : Meminj}
  {m m' m'' tm : Mem} {b : Block} {ofs : Ptrofs} {c : MemoryChunk} {t t' : Trace} {args targs : List Val}

theorem EventvalMatch.type (h : EventvalMatch se ev ty v) : v.has_type ty := by cases h <;> trivial

theorem EventvalMatch.defined (h : EventvalMatch se ev ty v) (l : Asmgen.Lessdef v v') : v' = v := by
  rcases l with rfl|rfl
  · cases h
  · rfl

theorem EventvalMatch.unique (h : EventvalMatch se ev ty v) (g : EventvalMatch se ev ty v') : v = v' := by
  cases h <;> cases g <;> try rfl
  next find _ _ find' => cases find.symm.trans find'; rfl

theorem EventvalMatch.valid (h : EventvalMatch se ev ty v) : eventval_valid se ev := by
  cases h <;> first | trivial | assumption

theorem EventvalMatch.eventval_type (h : EventvalMatch se ev ty v) : ARM.eventval_type ev = ty := by
  cases h <;> rfl

theorem EventvalMatch.receptive (h : EventvalMatch se ev ty v) (ok : eventval_valid se ev')
    (e : ARM.eventval_type ev = ARM.eventval_type ev') : ∃ v', EventvalMatch se ev' ty v' := by
  rw [h.eventval_type] at e
  subst e
  cases ev' with
  | EVptr_global id o =>
    have : ∃ b, se.symbols id = some b := by
      have := ok
      simp only [eventval_valid,Senv.public_symbol,Bool.and_eq_true] at this
      exact Option.isSome_iff_exists.mp this.1
    obtain ⟨b,hb⟩ := this
    exact ⟨_,.ptr id b o ok hb⟩
  | _ => exact ⟨_,by constructor⟩

theorem EventvalMatch.inject (h : EventvalMatch se ev ty v) (s : Separation.SenvInject j se)
    (i : Val.inject j v v') : EventvalMatch se ev ty v' := by
  cases h with
  | ptr id b ofs pub find =>
    cases i with
    | ptr _ _ _ _ _ map e =>
      rw [s.symbols id b find] at map
      cases map
      rw [e,show I32.add ofs (I32.repr 0) = ofs from BitVec.add_zero ofs]
      exact .ptr id b ofs pub find
  | _ => cases i; constructor

theorem EventvalMatch.self_inject (h : EventvalMatch se ev ty v) (s : Separation.SenvInject j se) :
    Val.inject j v v := by
  cases h with
  | ptr id b ofs pub find => exact .ptr _ _ _ _ _ (s.symbols id b find) (BitVec.add_zero ofs).symm
  | _ => constructor

theorem Shown.unique (h : Shown se ev ty v) (g : Shown se ev' ty v) : ev = ev' := by
  obtain ⟨h,hn⟩ := h
  obtain ⟨g,gn⟩ := g
  cases h <;> cases g <;> try rfl
  next find _ _ find' => rw [(hn _ _ rfl _ find).2 _ find']

theorem ShownList.unique {evs evs' : List Eventval} {tys : List Typ} {vs : List Val}
    (h : ShownList se evs tys vs) (g : ShownList se evs' tys vs) : evs = evs' := by
  induction h generalizing evs' with
  | nil => cases g; rfl
  | cons h _ ih => cases g with | cons g gs => rw [h.unique g,ih gs]

theorem ShownList.defined {evs : List Eventval} {tys : List Typ} {vs vs' : List Val}
    (h : ShownList se evs tys vs) (l : ListForall2 Asmgen.Lessdef vs vs') : vs' = vs := by
  induction h generalizing vs' with
  | nil => cases l; rfl
  | cons h _ ih => cases l with | cons l ls => rw [h.1.defined l,ih ls]

theorem ShownList.inject {evs : List Eventval} {tys : List Typ} {vs vs' : List Val}
    (h : ShownList se evs tys vs) (s : Separation.SenvInject j se) (l : Val.inject_list j vs vs') :
    ShownList se evs tys vs' := by
  induction h generalizing vs' with
  | nil => cases l; exact .nil
  | cons h _ ih => cases l with | cons l ls => exact .cons ⟨h.1.inject s l,h.2⟩ (ih ls)

/-! ## Calls that leave the memory alone -/

private theorem quiet_inject {sem : Sem} {t : Trace} (i : Inject j m tm) (call : sem se targs tm t v' tm)
    (hv : Val.inject j v v') :
    ∃ j' tv tm', sem se targs tm t tv tm' ∧ Val.inject j' v tv ∧ Inject j' m tm' ∧
      Mem.unchanged_on (loc_out_of_reach j m) tm tm' ∧ inject_incr j j' ∧ inject_separated j j' m tm :=
  ⟨j,v',tm,call,hv,i,Mem.unchanged_on_refl _ _,fun _ _ _ h => h,fun _ _ _ n h => by rw [n] at h; cases h⟩

theorem _root_.LCC.ARM.MatchTraces.silent_left (h : MatchTraces se [] t) : t = [] := by cases h; rfl

theorem vload_ok (cfg : Config) (c : MemoryChunk) : SemOk (vload cfg c) (ef_sig (.EF_vload c)) where
  typed := by
    rintro _ _ _ _ _ _ ⟨h⟩
    have e : proj_sig_res (ef_sig (.EF_vload c)) = type_of_chunk c := by cases c <;> rfl
    rw [e]
    cases h with
    | vol => exact Val.load_result_type _ _
    | nonvol _ h => exact Memory.loadv_type h
  single := by rintro _ _ _ _ _ _ ⟨_|_⟩ <;> simp
  max_perm := by rintro _ _ _ _ _ _ ⟨h⟩ _ _ _ _ p; exact p
  extend := by
    rintro _ _ _ _ _ _ targs tm ⟨h⟩ l x
    obtain _|⟨l₀,⟨⟩⟩ := l
    cases l₀.resolve_left (by simp)
    cases h with
    | vol hv name h => exact ⟨_,_,.intro (.vol hv name h),.inr rfl,x⟩
    | nonvol hv h =>
      obtain ⟨tv,h',l⟩ := x.load h
      exact ⟨_,_,.intro (.nonvol hv h'),l,x⟩
  inject := by
    rintro se _ _ _ _ _ j tm targs s ⟨h⟩ i l
    rename_i b o
    obtain _|⟨l₀,⟨⟩⟩ := l
    cases l₀ with
    | ptr _ _ b' o' d map e =>
    cases h with
    | @vol id ev v hv name h =>
      have mb := s.symbols id b name.1
      rw [map] at mb; cases mb
      rw [show o' = o from e.trans (BitVec.add_zero o)]
      exact quiet_inject i (.intro (.vol hv name h)) ((h.self_inject s).load_result c)
    | nonvol hv h =>
      obtain ⟨v',h',iv⟩ := i.loadv h (.ptr b o b' o' d map e)
      exact quiet_inject i (.intro (.nonvol ((s.volatile b b' d map).trans hv) h')) iv
  receptive := by
    rintro se _ _ _ t' _ _ ⟨h⟩ mt
    cases h with
    | vol hv name h =>
      cases mt with
      | vload _ _ _ _ r₂ _ ok e =>
      obtain ⟨v',h'⟩ := h.receptive ok e
      exact ⟨_,_,.intro (.vol hv name h')⟩
    | nonvol hv h => cases mt; exact ⟨_,_,.intro (.nonvol hv h)⟩
  determinate := by
    rintro se _ _ _ _ _ _ _ _ ⟨h⟩ ⟨g⟩
    cases h with
    | vol hv name h =>
      cases g with
      | vol hv' name' h' =>
        cases name.2 _ name'.1
        refine ⟨.vload _ _ _ _ _ h.valid h'.valid (h.eventval_type.trans h'.eventval_type.symm),fun e => ?_⟩
        cases e; exact ⟨by rw [h.unique h'],rfl⟩
      | nonvol hv' => rw [hv] at hv'; cases hv'
    | nonvol hv h =>
      cases g with
      | vol hv' => rw [hv] at hv'; cases hv'
      | nonvol _ h' => exact ⟨.silent,fun _ => ⟨Option.some.inj (h.symm.trans h'),rfl⟩⟩

private theorem perm_of {m m' : Mem} (h : m'.mem_access = m.mem_access) {b : Block} {ofs : Int} {k : PermKind}
    {p : Permission} (g : Mem.perm m' b ofs k p) : Mem.perm m b ofs k p := by
  simpa only [Mem.perm,h] using g

private theorem store_reach (s : Memory.storev cfg c m (.Vptr b ofs) v = some m') {b' : Block} {d : Int}
    (map : j b = some (b',d)) {ofs' : Ptrofs} {tm' : Mem} (i : Inject j m tm)
    (e : ofs' = I32.add ofs (I32.repr d)) (s' : Memory.storev cfg c tm (.Vptr b' ofs') v' = some tm') :
    Mem.unchanged_on (loc_out_of_reach j m) tm tm' := by
  have r := Memory.store_range s
  have ne : ∀ x, I32.unsigned ofs ≤ x → x < I32.unsigned ofs + size_chunk c → Mem.perm m b x .Max .Nonempty :=
    fun x lo hi => Mem.perm_implies _ _ _ _ _ _ (Mem.perm_cur_max _ _ _ _ (r x ⟨lo,hi⟩)) (.perm_any_N _)
  apply Memory.store_unchanged_on (cfg := cfg) (c := c) (v := v') s'
  intro x lo hi out
  have a := i.address map ofs (.inl (ne _ (Int.le_refl _) (by have := size_chunk_pos c; omega)))
  rw [← e] at a
  exact out b d map (ne _ (by omega) (by omega))

theorem vstore_ok (cfg : Config) (c : MemoryChunk) : SemOk (vstore cfg c) (ef_sig (.EF_vstore c)) where
  typed := by rintro _ _ _ _ _ _ ⟨h⟩; trivial
  single := by rintro _ _ _ _ _ _ ⟨_|_⟩ <;> simp
  max_perm := by
    rintro _ _ _ _ _ _ ⟨h⟩ _ _ _ _ p
    cases h with
    | vol => exact p
    | nonvol _ h => exact perm_of (Memory.store_access h) p
  extend := by
    rintro _ _ _ _ _ _ targs tm ⟨h⟩ l x
    obtain _|⟨l₀,_|⟨l₁,⟨⟩⟩⟩ := l
    cases l₀.resolve_left (by simp)
    cases h with
    | vol hv name h =>
      have e := h.1.defined (l₁.elim (fun e => by subst e; exact .inl (by cases c <;> rfl)) (fun e => .inr (congrArg _ e)))
      exact ⟨_,_,.intro (.vol hv name (e ▸ h)),.inr rfl,x⟩
    | nonvol hv h =>
      obtain ⟨tm',h',x⟩ := x.store h l₁
      exact ⟨_,_,.intro (.nonvol hv h'),.inr rfl,x⟩
  inject := by
    rintro se _ _ _ _ _ j tm targs s ⟨h⟩ i l
    rename_i v b o
    obtain _|⟨l₀,_|⟨l₁,⟨⟩⟩⟩ := l
    cases l₀ with
    | ptr _ _ b' o' d map e =>
    cases h with
    | @vol id ev hv name h =>
      have mb := s.symbols id b name.1
      rw [map] at mb; cases mb
      rw [show o' = o from e.trans (BitVec.add_zero o)]
      exact quiet_inject i (.intro (.vol hv name ⟨h.1.inject s (l₁.load_result c),h.2⟩)) (.undef _)
    | nonvol hv h =>
      obtain ⟨tm',h',i'⟩ := i.storev h (.ptr b o b' o' d map e) l₁
      exact ⟨j,_,tm',.intro (.nonvol ((s.volatile b b' d map).trans hv) h'),.undef _,i',store_reach h map i e h',
        fun _ _ _ h => h,fun _ _ _ n h => by rw [n] at h; cases h⟩
  receptive := by
    rintro se _ _ _ t' _ _ ⟨h⟩ mt
    cases h with
    | vol hv name h => cases mt; exact ⟨_,_,.intro (.vol hv name h)⟩
    | nonvol hv h => cases mt; exact ⟨_,_,.intro (.nonvol hv h)⟩
  determinate := by
    rintro se _ _ _ _ _ _ _ _ ⟨h⟩ ⟨g⟩
    cases h with
    | vol hv name h =>
      cases g with
      | vol hv' name' h' =>
        cases name.2 _ name'.1
        cases h.unique h'
        exact ⟨.vstore ..,fun _ => ⟨rfl,rfl⟩⟩
      | nonvol hv' => rw [hv] at hv'; cases hv'
    | nonvol hv h =>
      cases g with
      | vol hv' => rw [hv] at hv'; cases hv'
      | nonvol _ h' => exact ⟨.silent,fun _ => ⟨rfl,Option.some.inj (h.symm.trans h')⟩⟩

/-! ## Dynamic memory -/

theorem alloc_parallel {lo hi : Int} {b₁ : Block} (i : Inject j m tm) (a : Mem.alloc m lo hi = (m',b₁)) :
    ∃ j' tm' b₂, Mem.alloc tm lo hi = (tm',b₂) ∧ Inject j' m' tm' ∧ inject_incr j j' ∧
      j' b₁ = some (b₂,0) ∧ ∀ b, b ≠ b₁ → j' b = j b := by
  obtain ⟨x,ax,acc,nxt⟩ : ∃ x, Mem.alloc (blank m) lo hi = (x,b₁) ∧ x.mem_access = m'.mem_access ∧
      x.nextblock = m'.nextblock := by cases a; exact ⟨_,rfl,rfl,rfl⟩
  obtain ⟨j',tm',b₂,ta,shape,up,new,same⟩ :=
    Mem.alloc_parallel_inject i.shape ax (Int.le_refl _) (Int.le_refl _)
  refine ⟨j',tm',b₂,ta,⟨shape_congr shape acc.symm nxt.symm rfl rfl,?_,?_⟩,up,new,same⟩
  · intro x o x' d map p
    by_cases e : x = b₁
    · subst e; rw [cell_alloc_new a]; exact .undef _
    · rw [same x e] at map
      have p := Mem.perm_alloc_4 _ _ _ _ _ a _ _ _ _ p e
      rw [cell_alloc a e,cell_alloc ta]
      · exact (i.contents x o x' d map p).incr up
      · rintro rfl; exact Mem.fresh_block_alloc _ _ _ _ _ ta (i.valid map).2
  · intro x x' d o map p
    by_cases e : x = b₁
    · subst e
      rw [new] at map; cases map
      have := I32.unsigned_range_2 o
      omega
    · rw [same x e] at map
      exact i.representable x x' d o map (p.imp (Mem.perm_alloc_4 _ _ _ _ _ a _ _ _ _ · e)
        (Mem.perm_alloc_4 _ _ _ _ _ a _ _ _ _ · e))

theorem free_parallel {lo hi d : Int} {b₁ b₂ : Block} (i : Inject j m tm) (f : Mem.free m b₁ lo hi = some m')
    (map : j b₁ = some (b₂,d)) :
    ∃ tm', Mem.free tm b₂ (lo+d) (hi+d) = some tm' ∧ Inject j m' tm' := by
  have fx : Mem.free (blank m) b₁ lo hi = some (Mem.unchecked_free (blank m) b₁ lo hi) :=
    if_pos (Mem.free_range_perm _ _ _ _ _ f)
  have e := Mem.free_result _ _ _ _ _ f
  obtain ⟨tm',tf,shape⟩ := Mem.free_parallel_inject i.shape fx map
  have left := i.free_left f
  refine ⟨tm',tf,shape_congr shape (by subst e; rfl) (by subst e; rfl) rfl rfl,?_,left.representable⟩
  intro x o x' d' mx p
  have := left.contents x o x' d' mx p
  simpa only [cell,Mem.free_contents _ _ _ _ _ tf] using this

theorem extend_store {o : Int} (x : Asmgen.Extends m tm) (s : Memory.store cfg c m b o v = some m') :
    ∃ tm', Memory.store cfg c tm b o v = some tm' ∧ Asmgen.Extends m' tm' := by
  have a := Memory.store_access s
  unfold Memory.store at s ⊢
  split at s <;> try contradiction
  next al =>
  obtain ⟨tm',s',e⟩ := Mem.storebytes_extends x.bytes s (Asmgen.encode_val_lessdef cfg c (.inr rfl))
  rw [if_pos al]
  exact ⟨tm',s',e,a.trans (x.permissions.trans (Mem.storebytes_access _ _ _ _ _ s').symm)⟩

theorem malloc_ok (cfg : Config) : SemOk (malloc cfg) (ef_sig .EF_malloc) where
  typed := by rintro _ _ _ _ _ _ ⟨⟩; trivial
  single := by rintro _ _ _ _ _ _ ⟨⟩; simp
  max_perm := by
    rintro _ _ _ _ _ _ ⟨ha,hs⟩ b o p hv hp
    exact Mem.perm_alloc_4 _ _ _ _ _ ha _ _ _ _ (perm_of (Memory.store_access hs) hp)
      (by rintro rfl; exact Mem.fresh_block_alloc _ _ _ _ _ ha hv)
  extend := by
    rintro _ _ _ _ _ _ targs tm ⟨ha,hs⟩ l x
    obtain _|⟨l₀,⟨⟩⟩ := l
    cases l₀.resolve_left (by simp)
    obtain ⟨tm₁,ta,x₁⟩ := x.alloc ha
    obtain ⟨tm₂,ts,x₂⟩ := extend_store x₁ hs
    exact ⟨_,_,.intro ta ts,.inr rfl,x₂⟩
  inject := by
    rintro se _ _ _ _ _ j tm targs s ⟨ha,hs⟩ i l
    obtain _|⟨l₀,⟨⟩⟩ := l
    cases l₀
    next sz m₁ b =>
    obtain ⟨j',tm₁,b₂,ta,i₁,up,new,same⟩ := alloc_parallel i ha
    obtain ⟨tm₂,ts,i₂⟩ := i₁.store new hs (.int sz)
    rw [Int.add_zero] at ts
    refine ⟨j',_,tm₂,.intro ta ts,.ptr _ _ _ _ _ new (BitVec.add_zero _).symm,i₂,?_,up,?_⟩
    · have u := Mem.unchanged_on_trans (Mem.alloc_unchanged_on (fun x _ => x ≠ b₂) ta)
        (Memory.store_unchanged_on ts fun _ _ _ n => n rfl)
      refine Mem.unchanged_on_implies _ _ _ _ u fun x _ _ hv => ?_
      rintro rfl
      exact Mem.fresh_block_alloc _ _ _ _ _ ta hv
    · intro x x' d n h
      by_cases e : x = b
      · subst e
        rw [new] at h; cases h
        exact ⟨Mem.fresh_block_alloc _ _ _ _ _ ha,Mem.fresh_block_alloc _ _ _ _ _ ta⟩
      · rw [same x e,n] at h; cases h
  receptive := by rintro _ _ _ _ _ _ _ ⟨ha,hs⟩ mt; cases mt; exact ⟨_,_,.intro ha hs⟩
  determinate := by
    rintro _ _ _ _ _ _ _ _ _ ⟨ha,hs⟩ ⟨ha',hs'⟩
    cases ha.symm.trans ha'
    exact ⟨.silent,fun _ => ⟨rfl,Option.some.inj (hs.symm.trans hs')⟩⟩

theorem extend_load {o : Int} {n : Int32} (x : Asmgen.Extends m tm)
    (l : Memory.load cfg c m b o = some (.Vint n)) : Memory.load cfg c tm b o = some (.Vint n) := by
  unfold Memory.load at l ⊢
  split at l <;> try contradiction
  next al =>
  obtain ⟨bs,hl,e⟩ := Option.map_eq_some_iff.mp l
  obtain ⟨tbs,tl,h⟩ := Mem.loadbytes_extends x.bytes hl
  rw [if_pos al,tl,Option.map_some,← (Asmgen.decode_val_lessdef cfg c h).resolve_left (by rw [e]; simp),e]

theorem free_ok (cfg : Config) : SemOk (free cfg) (ef_sig .EF_free) where
  typed := by rintro _ _ _ _ _ _ (_|_) <;> trivial
  single := by rintro _ _ _ _ _ _ (_|_) <;> simp
  max_perm := by
    rintro _ _ _ _ _ _ (⟨_,hf⟩|_) b o p _ hp
    · exact Mem.perm_free_3 _ _ _ _ _ hf _ _ _ _ hp
    · exact hp
  extend := by
    rintro _ _ _ _ _ _ targs tm (⟨hl,hf⟩|_) l x
    · obtain _|⟨l₀,⟨⟩⟩ := l
      cases l₀.resolve_left (by simp)
      obtain ⟨tm',tf,x'⟩ := x.free hf
      exact ⟨_,_,.ptr (extend_load x hl) tf,.inr rfl,x'⟩
    · obtain _|⟨l₀,⟨⟩⟩ := l
      cases l₀.resolve_left (by simp [Vnullptr,Vzero])
      exact ⟨_,_,.null,.inr rfl,x⟩
  inject := by
    rintro se _ _ _ _ _ j tm targs s h i l
    cases h with
    | @ptr _ b lo sz m m' hl hf =>
      obtain _|⟨l₀,⟨⟩⟩ := l
      cases l₀ with
      | ptr _ _ b' lo' d map e =>
      obtain ⟨tv,tl,iv⟩ := i.load map hl
      cases iv
      obtain ⟨tm',tf,i'⟩ := free_parallel i hf map
      have r := Memory.load_range hl
      have a := i.address map lo (.inr (Mem.perm_implies _ _ _ _ _ _ (Mem.perm_cur_max _ _ _ _
        (r.1 _ (by rw [show size_chunk .Mint32 = 4 from rfl]; omega))) (.perm_any_N _)))
      rw [← e] at a
      rw [show I32.unsigned lo - 4 + d = I32.unsigned lo' - 4 by omega] at tl tf
      rw [show I32.unsigned lo + I32.unsigned sz + d = I32.unsigned lo' + I32.unsigned sz by omega] at tf
      refine ⟨j,_,tm',.ptr tl tf,.undef _,i',?_,fun _ _ _ h => h,fun _ _ _ n h => by rw [n] at h; cases h⟩
      apply Mem.free_unchanged_on _ tf
      intro x lo hi out
      exact out b d map (Mem.perm_implies _ _ _ _ _ _ (Mem.perm_cur_max _ _ _ _
        (Mem.free_range_perm _ _ _ _ _ hf (x-d) (by omega))) (.perm_any_N _))
    | null =>
      obtain _|⟨l₀,⟨⟩⟩ := l
      cases l₀
      exact quiet_inject i .null (.undef _)
  receptive := by
    rintro _ _ _ _ _ _ _ h mt
    cases h <;> cases mt
    · exact ⟨_,_,.ptr ‹_› ‹_›⟩
    · exact ⟨_,_,.null⟩
  determinate := by
    rintro _ _ _ _ _ _ _ _ _ h g
    cases h with
    | ptr hl hf =>
      cases g with
      | ptr hl' hf' =>
        cases hl.symm.trans hl'
        exact ⟨.silent,fun _ => ⟨rfl,Option.some.inj (hf.symm.trans hf')⟩⟩
    | null => cases g; exact ⟨.silent,fun _ => ⟨rfl,rfl⟩⟩

/-! ## Block copies -/

/-- Writing no bytes changes no cell. -/
private theorem inject_same (i : Inject j m tm) {m' tm' : Mem} (a : m'.mem_access = m.mem_access)
    (n : m'.nextblock = m.nextblock) (ta : tm'.mem_access = tm.mem_access) (tn : tm'.nextblock = tm.nextblock)
    (e : ∀ b o, cell m' b o = cell m b o) (te : ∀ b o, cell tm' b o = cell tm b o) : Inject j m' tm' := by
  refine ⟨shape_congr i.shape a n ta tn,?_,?_⟩
  · intro b o b' d map p
    rw [e,te]
    exact i.contents b o b' d map (perm_of a p)
  · intro b b' d o map p
    exact i.representable b b' d o map (p.imp (perm_of a) (perm_of a))

private theorem cells_empty {b : Block} {o : Int} (s : Mem.storebytes m b o [] = some m') (x : Block) (q : Int) :
    cell m' x q = cell m x q :=
  cell_storebytes s x q (.inr (by simp only [List.length_nil]; omega))

theorem memcpy_ok (sz al : Int) : SemOk (memcpy sz al) (ef_sig (.EF_memcpy sz al)) where
  typed := by rintro _ _ _ _ _ _ ⟨⟩; trivial
  single := by rintro _ _ _ _ _ _ ⟨⟩; simp
  max_perm := by
    rintro _ _ _ _ _ _ h _ _ _ _ p
    cases h with
    | intro _ _ _ _ _ _ _ hs => exact perm_of (Mem.storebytes_access _ _ _ _ _ hs) p
  extend := by
    rintro _ _ _ _ _ _ targs tm h l x
    cases h with
    | intro hal hsz halSz hsrc hdst hsep hl hs =>
    obtain _|⟨l₀,_|⟨l₁,⟨⟩⟩⟩ := l
    cases l₀.resolve_left (by simp)
    cases l₁.resolve_left (by simp)
    obtain ⟨bs,tl,h⟩ := Mem.loadbytes_extends x.bytes hl
    obtain ⟨tm',ts,x'⟩ := Mem.storebytes_extends x.bytes hs h
    refine ⟨_,_,.intro hal hsz halSz hsrc hdst hsep tl ts,.inr rfl,x',?_⟩
    exact (Mem.storebytes_access _ _ _ _ _ hs).trans
      (x.permissions.trans (Mem.storebytes_access _ _ _ _ _ ts).symm)
  inject := by
    rintro se _ m _ _ m' j tm targs s h i l
    cases h with
    | @intro _ bdst odst bsrc osrc _ bytes _ hal hsz halSz hsrc hdst hsep hl hs =>
    obtain _|⟨l₀,_|⟨l₁,⟨⟩⟩⟩ := l
    cases l₀ with
    | ptr _ _ bdst' odst' dd mapd ed =>
    cases l₁ with
    | ptr _ _ bsrc' osrc' ds maps es =>
    have reach : ∀ (_ : inject_incr j j) , inject_separated j j m tm := fun _ _ _ _ n h => by rw [n] at h; cases h
    by_cases hz : sz = 0
    · subst hz
      cases Option.some.inj (hl.symm.trans (Mem.loadbytes_empty m bsrc _ 0 (Int.le_refl _)))
      obtain ⟨tm',ts⟩ := Mem.range_perm_storebytes tm bdst' (I32.unsigned odst') []
        (by intro x hx; simp only [List.length_nil] at hx; omega)
      refine ⟨j,_,tm',.intro hal hsz halSz (fun h => absurd h (by omega)) (fun h => absurd h (by omega)) (by omega)
        (Mem.loadbytes_empty tm _ _ 0 (Int.le_refl _)) ts,.undef _,?_,?_,fun _ _ _ h => h,reach (fun _ _ _ h => h)⟩
      · exact inject_same i (Mem.storebytes_access _ _ _ _ _ hs) (Mem.nextblock_storebytes _ _ _ _ _ hs)
          (Mem.storebytes_access _ _ _ _ _ ts) (Mem.nextblock_storebytes _ _ _ _ _ ts) (cells_empty hs) (cells_empty ts)
      · apply Mem.storebytes_unchanged_on _ ts
        intro x lo hi; simp only [List.length_nil] at hi; omega
    have pos : 0 < sz := by omega
    have len : (bytes.length : Int) = sz := by
      rw [Mem.loadbytes_length _ _ _ _ _ hl,Int.toNat_of_nonneg hsz]
    have rs : Mem.range_perm m bsrc (I32.unsigned osrc) (I32.unsigned osrc + sz) .Cur .Nonempty := fun x hx =>
      Mem.perm_implies _ _ _ _ _ _ (Mem.loadbytes_range_perm _ _ _ _ _ hl x hx) (.perm_any_N _)
    have rd : Mem.range_perm m bdst (I32.unsigned odst) (I32.unsigned odst + sz) .Cur .Nonempty := fun x hx =>
      Mem.perm_implies _ _ _ _ _ _ (Mem.storebytes_range_perm _ _ _ _ _ hs x (by rw [len]; exact hx)) (.perm_any_N _)
    have near : ∀ {b b' : Block} {o o' : Ptrofs} {d : Int}, j b = some (b',d) → o' = I32.add o (I32.repr d) →
        Mem.range_perm m b (I32.unsigned o) (I32.unsigned o + sz) .Cur .Nonempty →
        I32.unsigned o + sz ≤ I32.modulus →
        I32.unsigned o' = I32.unsigned o + d ∧ I32.unsigned o' + sz ≤ I32.modulus := by
      intro b b' o o' d map e r top
      have a := i.address map o (.inl (Mem.perm_cur_max _ _ _ _ (r _ (by omega))))
      rw [← e] at a
      have u := I32.unsigned_range o
      have last : I32.unsigned (I32.repr (I32.unsigned o + sz - 1)) = I32.unsigned o + sz - 1 :=
        I32.unsigned_repr _ (by omega) (by have : I32.max_unsigned = I32.modulus - 1 := rfl; omega)
      have q := (i.representable b b' d (I32.repr (I32.unsigned o + sz - 1)) map
        (.inl (by rw [last]; exact Mem.perm_cur_max _ _ _ _ (r _ (by omega))))).2.2
      rw [last] at q
      have : I32.max_unsigned = I32.modulus - 1 := rfl
      exact ⟨a,by omega⟩
    obtain ⟨as,ts⟩ := near maps es rs (hsrc pos).2
    obtain ⟨ad,td⟩ := near mapd ed rd (hdst pos).2
    obtain ⟨bytes',tl,hb⟩ := i.loadbytes maps hl
    obtain ⟨tm',st,i'⟩ := i.storebytes mapd hs hb
    rw [← as] at tl
    rw [← ad] at st
    refine ⟨j,_,tm',.intro hal hsz halSz (fun _ => ⟨?_,ts⟩) (fun _ => ⟨?_,td⟩) ?_ tl st,.undef _,i',?_,
      fun _ _ _ h => h,reach (fun _ _ _ h => h)⟩
    · rw [as]; exact Mem.aligned_area_inject i.shape hal pos halSz rs (hsrc pos).1 maps
    · rw [ad]; exact Mem.aligned_area_inject i.shape hal pos halSz rd (hdst pos).1 mapd
    · rw [as,ad]
      exact Mem.disjoint_or_equal_inject i.shape maps mapd (fun x hx => Mem.perm_cur_max _ _ _ _ (rs x hx))
        (fun x hx => Mem.perm_cur_max _ _ _ _ (rd x hx)) pos hsep
    · apply Mem.storebytes_unchanged_on _ st
      intro x lo hi out
      rw [← hb.length_eq,len] at hi
      exact out bdst dd mapd (Mem.perm_cur_max _ _ _ _ (rd _ (by omega)))
  receptive := by
    rintro _ _ _ _ _ _ _ h mt
    cases h with
    | intro a b c d e f g h => cases mt; exact ⟨_,_,.intro a b c d e f g h⟩
  determinate := by
    rintro _ _ _ _ _ _ _ _ _ h g
    cases h with
    | intro _ _ _ _ _ _ hl hs =>
    cases g with
    | intro _ _ _ _ _ _ hl' hs' =>
    cases hl.symm.trans hl'
    exact ⟨.silent,fun _ => ⟨rfl,Option.some.inj (hs.symm.trans hs')⟩⟩

/-! ## Annotations and builtin functions -/

theorem annot_ok (kind : Pos) (text : String) (targs : List Typ) :
    SemOk (annot text targs) (ef_sig (.EF_annot kind text targs)) where
  typed := by rintro _ _ _ _ _ _ ⟨⟩; trivial
  single := by rintro _ _ _ _ _ _ ⟨⟩; simp
  max_perm := by rintro _ _ _ _ _ _ ⟨⟩ _ _ _ _ p; exact p
  extend := by
    rintro _ _ _ _ _ _ targs tm ⟨h⟩ l x
    cases h.defined l
    exact ⟨_,_,.intro h,.inr rfl,x⟩
  inject := by
    rintro se _ _ _ _ _ j tm targs s ⟨h⟩ i l
    exact quiet_inject i (.intro (h.inject s l)) (.undef _)
  receptive := by rintro _ _ _ _ _ _ _ ⟨h⟩ mt; cases mt; exact ⟨_,_,.intro h⟩
  determinate := by
    rintro _ _ _ _ _ _ _ _ _ ⟨h⟩ ⟨g⟩
    cases h.unique g
    exact ⟨.annot ..,fun _ => ⟨rfl,rfl⟩⟩

theorem annotVal_ok (kind : Pos) (text : String) (targ : Typ) :
    SemOk (annotVal text targ) (ef_sig (.EF_annot_val kind text targ)) where
  typed := by
    rintro _ _ _ _ _ _ ⟨h⟩
    have e : proj_sig_res (ef_sig (.EF_annot_val kind text targ)) = targ := by cases targ <;> rfl
    rw [e]; exact h.1.type
  single := by rintro _ _ _ _ _ _ ⟨⟩; simp
  max_perm := by rintro _ _ _ _ _ _ ⟨⟩ _ _ _ _ p; exact p
  extend := by
    rintro _ _ _ _ _ _ targs tm ⟨h⟩ l x
    obtain _|⟨l₀,⟨⟩⟩ := l
    cases h.1.defined l₀
    exact ⟨_,_,.intro h,.inr rfl,x⟩
  inject := by
    rintro se _ _ _ _ _ j tm targs s ⟨h⟩ i l
    obtain _|⟨l₀,⟨⟩⟩ := l
    exact quiet_inject i (.intro ⟨h.1.inject s l₀,h.2⟩) l₀
  receptive := by rintro _ _ _ _ _ _ _ ⟨h⟩ mt; cases mt; exact ⟨_,_,.intro h⟩
  determinate := by
    rintro _ _ _ _ _ _ _ _ _ ⟨h⟩ ⟨g⟩
    cases h.unique g
    exact ⟨.annot ..,fun _ => ⟨rfl,rfl⟩⟩

theorem debug_ok (kind : Pos) (text : Ident) (targs : List Typ) :
    SemOk debug (ef_sig (.EF_debug kind text targs)) where
  typed := by rintro _ _ _ _ _ _ ⟨⟩; trivial
  single := by rintro _ _ _ _ _ _ ⟨⟩; simp
  max_perm := by rintro _ _ _ _ _ _ ⟨⟩ _ _ _ _ p; exact p
  extend := by rintro _ _ _ _ _ _ targs tm ⟨⟩ l x; exact ⟨_,_,.intro,.inr rfl,x⟩
  inject := by rintro se _ _ _ _ _ j tm targs s ⟨⟩ i l; exact quiet_inject i .intro (.undef _)
  receptive := by rintro _ _ _ _ _ _ _ ⟨⟩ mt; cases mt; exact ⟨_,_,.intro⟩
  determinate := by rintro _ _ _ _ _ _ _ _ _ ⟨⟩ ⟨⟩; exact ⟨.silent,fun _ => ⟨rfl,rfl⟩⟩

theorem builtin_ok (cfg : Config) (b : standard_builtin) : SemOk (builtin cfg b) (standard_builtin_sig b) where
  typed := by rintro _ _ _ _ _ _ ⟨h⟩; exact Builtins.function_type h
  single := by rintro _ _ _ _ _ _ ⟨⟩; simp
  max_perm := by rintro _ _ _ _ _ _ ⟨⟩ _ _ _ _ p; exact p
  extend := by
    rintro _ _ _ _ _ _ targs tm ⟨h⟩ l x
    obtain ⟨v',h',l⟩ := Builtins.function_lessdef h l
    exact ⟨_,_,.intro h',l,x⟩
  inject := by
    rintro se _ _ _ _ _ j tm targs s ⟨h⟩ i l
    obtain ⟨v',h',l⟩ := Builtins.function_inject h l
    exact quiet_inject i (.intro h') l
  receptive := by rintro _ _ _ _ _ _ _ ⟨h⟩ mt; cases mt; exact ⟨_,_,.intro h⟩
  determinate := by
    rintro _ _ _ _ _ _ _ _ _ ⟨h⟩ ⟨g⟩
    exact ⟨.silent,fun _ => ⟨Option.some.inj (h.symm.trans g),rfl⟩⟩

/-! ## System calls -/

/-- What a function with this result type returns: a small integer fits its
    type, and a function without result returns no value. -/
def returned : Xtype → Val → Val
  | .Xbool,.Vint n => .Vint (if n = I32.zero then I32.zero else I32.one)
  | .Xint8signed,.Vint n => .Vint (I32.sign_ext 8 n)
  | .Xint8unsigned,.Vint n => .Vint (I32.zero_ext 8 n)
  | .Xint16signed,.Vint n => .Vint (I32.sign_ext 16 n)
  | .Xint16unsigned,.Vint n => .Vint (I32.zero_ext 16 n)
  | .Xbool,_ | .Xint8signed,_ | .Xint8unsigned,_ | .Xint16signed,_ | .Xint16unsigned,_ | .Xvoid,_ => .Vundef
  | _,v => v

theorem returned_type {x : Xtype} {v : Val} (h : v.has_type (proj_xtype x)) :
    (returned x v).has_type (proj_xtype x) := by
  cases x <;> cases v <;> first | exact h | trivial

theorem returned_inject {x : Xtype} {v v' : Val} (h : Val.inject j v v') :
    Val.inject j (returned x v) (returned x v') := by
  cases h <;> cases x <;> first | exact .undef _ | constructor <;> assumption | constructor

/-- A function whose call is one event, which contains the arguments and a
    result chosen by the environment. -/
inductive syscall (name : String) (sg : Signature) : Sem where
  | intro {se vs v m evs ev} (h : ShownList se evs (proj_sig_args sg) vs) (r : EventvalMatch se ev (proj_sig_res sg) v) :
      syscall name sg se vs m [.Event_syscall name evs ev] (returned sg.sig_res v) m

theorem syscall_ok (name : String) (sg : Signature) : SemOk (syscall name sg) sg where
  typed := by rintro _ _ _ _ _ _ ⟨_,r⟩; exact returned_type r.type
  single := by rintro _ _ _ _ _ _ ⟨⟩; simp
  max_perm := by rintro _ _ _ _ _ _ ⟨⟩ _ _ _ _ p; exact p
  extend := by
    rintro _ _ _ _ _ _ targs tm ⟨h,r⟩ l x
    cases h.defined l
    exact ⟨_,_,.intro h r,.inr rfl,x⟩
  inject := by
    rintro se _ _ _ _ _ j tm targs s ⟨h,r⟩ i l
    exact quiet_inject i (.intro (h.inject s l) r) (returned_inject (r.self_inject s))
  receptive := by
    rintro _ _ _ _ _ _ _ ⟨h,r⟩ mt
    cases mt with
    | syscall _ _ _ _ _ ok e =>
    obtain ⟨v,r⟩ := r.receptive ok e
    exact ⟨_,_,.intro h r⟩
  determinate := by
    rintro _ _ _ _ _ _ _ _ _ ⟨h,r⟩ ⟨g,q⟩
    cases h.unique g
    refine ⟨.syscall _ _ _ _ r.valid q.valid (r.eventval_type.trans q.eventval_type.symm),fun e => ?_⟩
    cases e
    exact ⟨congrArg _ (r.unique q),rfl⟩

end Events

/-! ## The semantics of external calls -/

/-- The meaning of functions defined elsewhere, which include the builtins
    without a known meaning, and of inline assembly. The two relations
    correspond to the axioms of CompCert. -/
structure Calls where
  functions : String → Signature → Sem
  assembly : String → Signature → Sem

structure Calls.Ok (calls : Calls) : Prop where
  functions : ∀ name sg, SemOk (calls.functions name sg) sg
  assembly : ∀ text sg, SemOk (calls.assembly text sg) sg

namespace Events

def named (cfg : Config) (calls : Calls) (name : String) (sg : Signature) : Sem :=
  match Builtins.known name sg with
  | some b => builtin cfg b
  | none => calls.functions name sg

/-- `Events.external_call` -/
def external_call (cfg : Config) (calls : Calls) : ExternalCall
  | .EF_external name sg => calls.functions name sg
  | .EF_builtin name sg | .EF_runtime name sg => named cfg calls name sg
  | .EF_vload c => vload cfg c
  | .EF_vstore c => vstore cfg c
  | .EF_malloc => malloc cfg
  | .EF_free => free cfg
  | .EF_memcpy sz al => memcpy sz al
  | .EF_annot _ text targs => annot text targs
  | .EF_annot_val _ text targ => annotVal text targ
  | .EF_inline_asm text sg _ => calls.assembly text sg
  | .EF_debug .. => debug

theorem named_ok (cfg : Config) {calls : Calls} (h : calls.Ok) (name : String) (sg : Signature) :
    SemOk (named cfg calls name sg) sg := by
  unfold named
  split
  · next b e => rw [← Builtins.known_sig e]; exact builtin_ok cfg b
  · exact h.functions name sg

/-- `Events.external_call_spec` -/
theorem external_call_spec (cfg : Config) {calls : Calls} (h : calls.Ok) (ef : ExternalFunction) :
    SemOk (external_call cfg calls ef) (ef_sig ef) := by
  cases ef with
  | EF_external name sg => exact h.functions name sg
  | EF_builtin name sg => exact named_ok cfg h name sg
  | EF_runtime name sg => exact named_ok cfg h name sg
  | EF_vload c => exact vload_ok cfg c
  | EF_vstore c => exact vstore_ok cfg c
  | EF_malloc => exact malloc_ok cfg
  | EF_free => exact free_ok cfg
  | EF_memcpy sz al => exact memcpy_ok sz al
  | EF_annot kind text targs => exact annot_ok kind text targs
  | EF_annot_val kind text targ => exact annotVal_ok kind text targ
  | EF_inline_asm text sg _ => exact h.assembly text sg
  | EF_debug kind text targs => exact debug_ok kind text targs

/-- The premise of the ARM backend theorems holds for these semantics. -/
theorem external_ok (cfg : Config) {calls : Calls} (h : calls.Ok) : ExternalOk (external_call cfg calls) :=
  .of (external_call_spec cfg h)

/-- All functions defined elsewhere are system calls, and inline assembly has
    no meaning. -/
def syscalls : Calls := ⟨syscall,fun _ _ _ _ _ _ _ _ => False⟩

theorem syscalls_ok : syscalls.Ok where
  functions := syscall_ok
  assembly _ _ :=
    ⟨fun h => h.elim,fun h => h.elim,fun h => h.elim,fun h => h.elim,fun _ h => h.elim,fun h => h.elim,fun h => h.elim⟩

/-! ## The calls that expansion turns into instructions -/

/-- `ext` gives the calls with a definite meaning that meaning. -/
structure Known (cfg : Config) (ext : ExternalCall) : Prop where
  memcpy : ∀ {sz al}, ext (.EF_memcpy sz al) = memcpy sz al
  annot : ∀ {kind text targs}, ext (.EF_annot kind text targs) = annot text targs
  annotVal : ∀ {kind text targ}, ext (.EF_annot_val kind text targ) = annotVal text targ
  builtin : ∀ {name sg b}, Builtins.known name sg = some b → ext (.EF_builtin name sg) = builtin cfg b

theorem external_known (cfg : Config) (calls : Calls) : Known cfg (external_call cfg calls) where
  memcpy := rfl
  annot := rfl
  annotVal := rfl
  builtin h := by simp only [external_call,named,h]

/-! ## Global environments give every block one name -/

theorem globalenv_names {F : Type} (p : Program F Unit) {id : Ident} {b : Block}
    (h : (Genv.globalenv p).symbols id = some b) : Names (Genv.globalenv p).toSenv id b := by
  have aux : ∀ (l : List (Ident × Globdef F Unit)) (ge : Genv F),
      ((∀ id b, ge.symbols id = some b → Pos.lt b ge.next) ∧
        ∀ id id' b, ge.symbols id = some b → ge.symbols id' = some b → id = id') →
      ∀ id id' b, (l.foldl Genv.add_global ge).symbols id = some b →
        (l.foldl Genv.add_global ge).symbols id' = some b → id = id' := by
    intro l
    induction l with
    | nil => exact fun _ h => h.2
    | cons d l ih =>
      intro ge ⟨below,inj⟩
      apply ih
      have look : ∀ x, (ge.add_global d).symbols x = if x = d.1 then some ge.next else ge.symbols x :=
        fun x => PTree.gsspec ..
      constructor
      · intro x y
        rw [look]
        split
        · rintro ⟨⟩; exact Pos.lt_succ _
        · exact fun g => Pos.lt_trans_succ (below x y g)
      · intro x x' y
        rw [look,look]
        split <;> split
        · intros; subst_vars; rfl
        · rintro ⟨⟩ g; exact absurd (below _ _ g) (Pos.lt_irrefl _)
        · rintro g ⟨⟩; exact absurd (below _ _ g) (Pos.lt_irrefl _)
        · exact inj _ _ _
  exact ⟨h,fun id' h' => aux _ _ ⟨fun _ _ h => by simp [Genv.symbols,Genv.empty] at h,
    fun _ _ _ h => by simp [Genv.symbols,Genv.empty] at h⟩ _ _ _ h' h⟩

end Events
end LCC.ARM
