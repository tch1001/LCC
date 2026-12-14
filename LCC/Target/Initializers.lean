/-
  Aggregate initializer translation on checked target layouts.
  Declared member types drive conversion and target storage drives offsets.
-/
import LCC.Target.Constval
import LCC.Target.InitDataSize

namespace LCC.Target.Initializers

open Ctypes Cop Csyntax LCC.Initializers
variable {t : Target}

def lookup (ce : Layout t) (id : Ident) : Res composite :=
  match ce.lookup id with
  | some co => .ok co
  | none => .error [.MSG "Undefined struct or union ", .CTX id]

def initBitfield (ce : Layout t) (s : state)
    (ty : Ctypes.type) (sz : intsize) (p w : Int)
    (i : initializer) (pos : Int) : Res state :=
  match i with
  | .Init_single a => do
      let v ← constvalCast ce a ty
      match v with
      | .int n => do
          let c ← loadInt t s pos sz
          let c' := bitfield_insert (Cshmgen.firstBit t sz p w) w c n
          storeInt t s pos sz c'
      | .undef =>
          .error (msg "undefined operation in bitfield initializer")
      | _ => .error (msg "type mismatch in bitfield initializer")
  | _ => .error (msg "bitfield initialized by composite initializer")

mutual
  private def initSizeMeasure : initializer → Nat
    | .Init_single _ => 1
    | .Init_array il | .Init_struct il => listSizeMeasure il + 1
    | .Init_union _ i => initSizeMeasure i + 1

  private def listSizeMeasure : initializer_list → Nat
    | .Init_nil => 0
    | .Init_cons i il => initSizeMeasure i + listSizeMeasure il + 1
end

mutual
  def initRec (ce : Layout t) (s : state)
      (ty : Ctypes.type) (i : initializer) (pos : Int) : Res state :=
    match i, ty with
    | .Init_single a, _ => do
        let d ← single ce ty a
        storeData t s pos d
    | .Init_array il, .Tarray tyelt nelt _ =>
        if length_initializer_list il ≤ max 0 nelt then
          initArray ce s tyelt il pos
        else Res.assertionFailed
    | .Init_struct il, .Tstruct id _ => do
        let co ← lookup ce id
        match co.co_su with
        | .Struct => initStruct ce s co.co_members il pos 0
        | .Union =>
            .error [.MSG "struct/union mismatch on ", .CTX id]
    | .Init_union f i₁, .Tunion id _ => do
        let co ← lookup ce id
        match co.co_su with
        | .Struct =>
            .error [.MSG "union/struct mismatch on ", .CTX id]
        | .Union => do
            let ty₁ ← field_type f co.co_members
            let (delta, layout) ← ce.unionOffset f co.co_members
            match layout with
            | .Full => initRec ce s ty₁ i₁ (pos + delta)
            | .Bits sz _ p w =>
                initBitfield ce s ty₁ sz p w i₁ (pos + delta)
    | _, _ => .error (msg "wrong type for compound initializer")
  termination_by (initSizeMeasure i, 2, 0)
  decreasing_by
    all_goals
      exact Prod.Lex.left _ _ (by simp [initSizeMeasure])

  def initArray (ce : Layout t) (s : state)
      (tyelt : Ctypes.type) (il : initializer_list) (pos : Int) : Res state :=
    match il with
    | .Init_nil => .ok s
    | .Init_cons i₁ il' => do
        let s₁ ← initRec ce s tyelt i₁ pos
        initArray ce s₁ tyelt il' (pos + ce.size tyelt)
  termination_by (listSizeMeasure il, 1, 0)
  decreasing_by
    all_goals
      exact Prod.Lex.left _ _ (by
        simp [listSizeMeasure]
        omega)

  def initStruct (ce : Layout t) (s : state)
      (ms : members) (il : initializer_list) (base pos : Int) : Res state :=
    match il with
    | .Init_nil => .ok s
    | .Init_cons i₁ il' =>
        initMembers ce s ms i₁ il' base pos
  termination_by (listSizeMeasure il, 1, 0)
  decreasing_by
    exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))

  def initMembers (ce : Layout t) (s : state)
      (ms : members) (i₁ : initializer) (il' : initializer_list)
      (base fieldPos : Int) : Res state :=
    match ms with
    | [] => .error (msg "too many elements in struct initializer")
    | m :: ms' =>
        if member_not_initialized m then
          initMembers ce s ms' i₁ il' base
            (ce.nextField fieldPos m)
        else do
          let (delta, layout) ← ce.layoutField fieldPos m
          let s₁ ←
            match layout with
            | .Full =>
                initRec ce s (type_member m) i₁ (base + delta)
            | .Bits sz _ p w =>
                initBitfield ce s (type_member m) sz p w i₁
                  (base + delta)
          initStruct ce s₁ ms' il' base (ce.nextField fieldPos m)
  termination_by
    (initSizeMeasure i₁ + listSizeMeasure il' + 1, 0, ms.length)
  decreasing_by
    all_goals
      first
      | exact Prod.Lex.left _ _ (by omega)
      | exact Prod.Lex.right _ (Prod.Lex.right _ (by simp))
end

def translate (ce : Layout t) (ty : Ctypes.type) (i : initializer) :
    Res (List InitData) := do
  let s₀ := initial_state (ce.size ty)
  let s₁ ← initRec ce s₀ ty i 0
  init_data_list_of_state s₁

theorem bitfield_sized {l : Layout t} {s s' : state} {ty : type}
    {sz : intsize} {p w pos : Int} {i : initializer} (hs : Sized t s)
    (h : initBitfield l s ty sz p w i pos = .ok s') :
    Sized t s' ∧ s'.total_size = s.total_size := by
  unfold initBitfield at h
  split at h
  · obtain ⟨v, _, he⟩ := Res.bind_inversion h
    split at he
    · obtain ⟨n, _, hn⟩ := Res.bind_inversion he
      exact ⟨store_sized hs hn, (storeData_bounds hn).2.2⟩
    · contradiction
    · contradiction
  · contradiction

theorem lookup_built (l : Layout built) (id : Ident) :
    lookup l id = lookup_composite l.builtEnv id := by
  rw [lookup, Layout.lookup_built]
  rfl

theorem initBitfield_built (l : Layout built) (s : state) (ty : type)
    (sz : intsize) (p w : Int) (i : initializer) (pos : Int) :
    initBitfield l s ty sz p w i pos =
      transl_init_bitfield l.builtEnv s ty sz p w i pos := by
  cases i
  case Init_struct => rfl
  case Init_array => rfl
  case Init_union => rfl
  rename_i a
  rw [initBitfield, transl_init_bitfield]
  dsimp only
  rw [← constvalCast_built]
  cases constvalCast l a ty with
  | error => rfl
  | ok v =>
    cases v with
    | int n =>
      change (do
        let c ← loadInt built s pos sz
        storeInt built s pos sz (bitfield_insert (Cshmgen.firstBit built sz p w) w c n)) =
        (do
        let c ← load_int s pos sz
        store_int s pos sz (bitfield_insert (first_bit sz p w) w c n))
      simp only [Cshmgen.firstBit_built, loadInt_built, storeInt_built]
    | _ => rfl

theorem initRec_built (l : Layout built) (s : state) (ty : type) (i : initializer) (pos : Int) :
    initRec l s ty i pos = transl_init_rec l.builtEnv s ty i pos := by
  apply initRec.induct l
    (motive1 := fun s ty i p => initRec l s ty i p = transl_init_rec l.builtEnv s ty i p)
    (motive2 := fun s ms il b p => initStruct l s ms il b p =
      transl_init_struct l.builtEnv s ms il b p)
    (motive3 := fun s ms i il b p => initMembers l s ms i il b p =
      transl_init_struct_members l.builtEnv s ms i il b p)
    (motive4 := fun s ty il p => initArray l s ty il p =
      transl_init_array l.builtEnv s ty il p)
  case case6 =>
    intro s ty i pos h1 h2 h3 h4
    rw [initRec.eq_def, transl_init_rec.eq_def]
    cases i <;> cases ty <;> first | rfl | exact False.elim (h1 _ rfl) | exact False.elim (h2 _ _ _ _ rfl rfl) |
      exact False.elim (h3 _ _ _ rfl rfl) | exact False.elim (h4 _ _ _ _ rfl rfl)
  all_goals
    intros
    first
    | rw [initRec.eq_def, transl_init_rec.eq_def]
    | rw [initArray.eq_def, transl_init_array.eq_def]
    | rw [initStruct.eq_def, transl_init_struct.eq_def]
    | rw [initMembers.eq_def, transl_init_struct_members.eq_def]
  all_goals
    simp_all only [single_built, storeData_built, initBitfield_built, lookup_built,
      Layout.nextField_built, Layout.unionOffset_built, Layout.layoutField_built, Layout.size_built,
      ↓reduceIte]
  all_goals rfl

theorem translate_built (l : Layout built) (ty : type) (i : initializer) :
    translate l ty i = transl_init l.builtEnv ty i := by
  rw [translate, transl_init, Layout.size_built]
  rw [initRec_built]

private def SizedOutput (t : Target) (s : state) (r : Res state) : Prop :=
  ∀ ⦃s'⦄, Sized t s → r = .ok s' → Sized t s' ∧ s'.total_size = s.total_size

private theorem initRec_sized (l : Layout t) (s : state) (ty : type)
    (i : initializer) (pos : Int) : SizedOutput t s (initRec l s ty i pos) := by
  apply initRec.induct l
    (motive1 := fun s ty i p => SizedOutput t s (initRec l s ty i p))
    (motive2 := fun s ms il b p => SizedOutput t s (initStruct l s ms il b p))
    (motive3 := fun s ms i il b p => SizedOutput t s (initMembers l s ms i il b p))
    (motive4 := fun s ty il p => SizedOutput t s (initArray l s ty il p))
  case case1 =>
    intro s ty p a s' hs h
    rw [initRec.eq_def] at h
    obtain ⟨d,_,he⟩ := Res.bind_inversion h
    exact ⟨store_sized hs he, (storeData_bounds he).2.2⟩
  case case2 =>
    intro s pos il ty n a hlen ih s' hs h
    rw [initRec.eq_def] at h
    dsimp only at h
    rw [if_pos hlen] at h
    exact ih hs h
  case case3 =>
    intro s pos il ty n a hlen s' hs h
    rw [initRec.eq_def] at h
    dsimp only at h
    rw [if_neg hlen] at h
    contradiction
  case case4 =>
    intro s pos il id a ih s' hs h
    rw [initRec.eq_def] at h
    obtain ⟨co,_,he⟩ := Res.bind_inversion h
    split at he
    · exact ih co hs he
    · contradiction
  case case5 =>
    intro s pos f i id a ih s' hs h
    rw [initRec.eq_def] at h
    obtain ⟨co,_,he⟩ := Res.bind_inversion h
    split at he
    · contradiction
    · obtain ⟨ty,_,he⟩ := Res.bind_inversion he
      obtain ⟨⟨d,bf⟩,_,he⟩ := Res.bind_inversion he
      cases bf with
      | Full => exact ih ty d hs he
      | Bits => exact bitfield_sized hs he
  case case6 =>
    intro s ty i pos h1 h2 h3 h4 s' hs h
    rw [initRec.eq_def] at h
    cases i <;> cases ty <;> first | contradiction | exact False.elim (h1 _ rfl) |
      exact False.elim (h2 _ _ _ _ rfl rfl) | exact False.elim (h3 _ _ _ rfl rfl) |
      exact False.elim (h4 _ _ _ _ rfl rfl)
  case case7 =>
    intro s ms b pos s' hs h
    rw [initStruct.eq_def] at h
    cases h
    exact ⟨hs,rfl⟩
  case case8 =>
    intro s ms b pos i il ih
    rw [initStruct.eq_def]
    exact ih
  case case9 =>
    intro s i il b pos s' hs h
    rw [initMembers.eq_def] at h
    cases h
  case case10 =>
    intro s i il b pos m ms hm ih
    rw [initMembers.eq_def]
    dsimp only
    rw [if_pos hm]
    exact ih
  case case11 =>
    intro s i il b pos m ms hm ih ih' s' hs h
    rw [initMembers.eq_def] at h
    dsimp only at h
    rw [if_neg hm] at h
    obtain ⟨⟨d,bf⟩,_,h⟩ := Res.bind_inversion h
    cases bf
    all_goals
      obtain ⟨mid,hmid,he⟩ := Res.bind_inversion h
      have hstep : Sized t mid ∧ mid.total_size = s.total_size := by
        first | exact ih' d hs hmid | exact bitfield_sized hs hmid
      obtain ⟨hs',he'⟩ := ih mid hstep.1 he
      exact ⟨hs',he'.trans hstep.2⟩
  case case12 =>
    intro s ty p s' hs h
    rw [initArray.eq_def] at h
    cases h
    exact ⟨hs,rfl⟩
  case case13 =>
    intro s ty p i il ih ih' s' hs h
    rw [initArray.eq_def] at h
    obtain ⟨mid,hmid,he⟩ := Res.bind_inversion h
    obtain ⟨hm,hm'⟩ := ih hs hmid
    obtain ⟨hs',he'⟩ := ih' mid hm he
    exact ⟨hs',he'.trans hm'⟩

theorem translate_size {l : Layout t} {ty : type} {i : initializer} {il : List InitData}
    (h : translate l ty i = .ok il) : t.initListSize il = l.size ty := by
  obtain ⟨s, hs, he⟩ := Res.bind_inversion h
  obtain ⟨hp,hsize⟩ := initRec_sized l _ ty i 0 (initial_sized t (l.nonnegative ty)) hs
  exact (finish_size hp he).trans hsize

def translateFor (t : Target) (p : Csyntax.program) (ty : type) (i : initializer) :
    Res (List InitData) := do
  let l ← t.layout p.prog_types
  translate l ty i

theorem translateFor_built (p : Csyntax.program) (ty : type) (i : initializer) :
    translateFor built p ty i = transl_init p.prog_comp_env ty i := by
  obtain ⟨ce,hce,he⟩ := Layout.layout_built p.prog_comp_env_eq
  simp only [translateFor, hce, Res.bind_def, Res.bind, translate_built, he]

theorem translateFor_size {p : Csyntax.program} {ty : type} {i : initializer}
    {il : List InitData} (h : translateFor t p ty i = .ok il) :
    ∃ ce, t.layout p.prog_types = .ok ce ∧ t.initListSize il = ce.size ty := by
  obtain ⟨ce,hce,he⟩ := Res.bind_inversion h
  exact ⟨ce,hce,translate_size he⟩

/-- At the deployed target, the bytes stored by the selected initializer
    path agree with those of the C initializer execution. -/
theorem translateFor_sound [ExternalCalls] (p : Csyntax.program) (m : Mem) (b : Block)
    (ty : type) (i : initializer) (m₁ : Mem) (data : List InitData)
    (hrange : Mem.range_perm m b 0 (Ctypes.sizeof p.prog_comp_env ty) .Cur .Writable)
    (hzeros : Initializersproof.reads_as_zeros m b 0 (Ctypes.sizeof p.prog_comp_env ty))
    (hexec : Initializersproof.exec_init (Csem.globalenv p) m b 0 .Full ty i m₁)
    (htrans : translateFor built p ty i = .ok data) :
    ∃ m₂, built.storeInitList (Csem.globalenv p).genv_genv b m 0 data = some m₂ ∧
      Mem.loadbytes m₂ b 0 (built.initListSize data) =
        Mem.loadbytes m₁ b 0 (Ctypes.sizeof p.prog_comp_env ty) := by
  rw [translateFor_built] at htrans
  simp only [storeInitList_built, initListSize_built]
  exact Initializersproof.transl_init_sound p m b ty i m₁ data hrange hzeros hexec htrans

end LCC.Target.Initializers
