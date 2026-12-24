theorem make_ptrofsconst_correct (n : Int) (e : Csharpminor.env)
    (le : Csharpminor.temp_env) (m : Mem) :
    Csharpminor.EvalExpr ge e le m (make_ptrofsconst n)
      (Vptrofs (POfs.repr n)) :=
  make_intconst_correct ge (I32.repr n) e le m

private theorem of_optbool_ne_ptr {ob : Option Bool} {b : Block} {i : Ptrofs} :
    Val.of_optbool ob ≠ .Vptr b i := by
  cases ob with
  | none => intro h; cases h
  | some x => cases x <;> intro h <;> cases h

private theorem map_of_bool_ne_ptr {ob : Option Bool} {b : Block} {i : Ptrofs} :
    ob.map Val.of_bool ≠ some (.Vptr b i) := by
  cases ob with
  | none => intro h; cases h
  | some x => cases x <;> intro h <;> cases h

/-- The comparison of a valid pointer with the null pointer. -/
private theorem cmpu_null_ptr {m : Mem} {b : Block} {i : Ptrofs} (c : Comparison)
    (hvalid : Val.weak_valid_ptr (Mem.valid_pointer m) b (POfs.unsigned i) = true) :
    Val.cmpu_bool (Mem.valid_pointer m) c (.Vptr b i) (.Vint I32.zero) = Val.cmp_different_blocks c := by
  simp [Val.cmpu_bool, Archi.ptr64, hvalid, I32.eq_true]

theorem make_cmpu_ne_zero_correct_ptr {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem} {a : Csharpminor.Expr}
    {b : Block} {i : Ptrofs}
    (heval : Csharpminor.EvalExpr ge e le m a (.Vptr b i))
    (_hptr : Archi.ptr64 = false)
    (hvalid : Mem.weak_valid_pointer m b (POfs.unsigned i) = true) :
    Csharpminor.EvalExpr ge e le m (make_cmpu_ne_zero a) Vone := by
  have hvalid' : Val.weak_valid_ptr (Mem.valid_pointer m) b (POfs.unsigned i) = true := by
    simpa [Val.weak_valid_ptr, Mem.weak_valid_pointer] using hvalid
  have hdefault : Csharpminor.EvalExpr ge e le m
      (.Ebinop (.Ocmpu .Cne) a (make_intconst I32.zero)) Vone := by
    apply Csharpminor.EvalExpr.eval_Ebinop heval
      (make_intconst_correct ge I32.zero e le m)
    show some (Val.cmpu _ _ _ _) = _
    rw [Val.cmpu, cmpu_null_ptr _ hvalid']
    rfl
  cases a with
  | Ebinop op left right =>
      cases op <;> try exact hdefault
      all_goals
        cases heval with
        | eval_Ebinop hleft hright hop =>
            first
              | exact absurd (Option.some.inj hop) of_optbool_ne_ptr
              | exact absurd hop map_of_bool_ne_ptr
  | _ => exact hdefault

private theorem ptrofs_of_int_eq (si : signedness) (n : Int32) :
    ptrofs_of_int si n = n := by
  cases si
  · exact I32.repr_signed n
  · exact I32.repr_unsigned n

private theorem make_add_ptr_int_correct
    {ty : Ctypes.type} {si : signedness}
    {a b c : Csharpminor.Expr} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem} {va vb v : Val}
    (hlink : linkorder cunit prog)
    (hmake : make_add_ptr_int cunit.prog_comp_env ty si a b = .ok c)
    (hevalA : Csharpminor.EvalExpr ge e le m a va)
    (hevalB : Csharpminor.EvalExpr ge e le m b vb)
    (hsem : sem_add_ptr_int prog.prog_comp_env ty si va vb = some v) :
    Csharpminor.EvalExpr ge e le m c v := by
  unfold make_add_ptr_int at hmake
  obtain ⟨sz, hsize, hfinal⟩ := Res.bind_inversion hmake
  simp only [Archi.ptr64, Bool.false_eq_true, if_false] at hfinal
  cases hfinal
  rw [transl_sizeof hlink hsize]
  cases va <;> cases vb <;>
    simp only [sem_add_ptr_int, Archi.ptr64, Bool.false_eq_true, if_false, ptrofs_of_int_eq] at hsem
  all_goals try contradiction
  all_goals cases hsem
  all_goals
    apply Csharpminor.EvalExpr.eval_Ebinop hevalA
      (Csharpminor.EvalExpr.eval_Ebinop
        (make_intconst_correct ge (I32.repr (Ctypes.sizeof prog.prog_comp_env ty))
          e le m) hevalB rfl)
    rfl

private theorem make_add_ptr_long_correct
    {ty : Ctypes.type} {a b c : Csharpminor.Expr}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {m : Mem}
    {va vb v : Val} (hlink : linkorder cunit prog)
    (hmake : make_add_ptr_long cunit.prog_comp_env ty a b = .ok c)
    (hevalA : Csharpminor.EvalExpr ge e le m a va)
    (hevalB : Csharpminor.EvalExpr ge e le m b vb)
    (hsem : sem_add_ptr_long prog.prog_comp_env ty va vb = some v) :
    Csharpminor.EvalExpr ge e le m c v := by
  unfold make_add_ptr_long at hmake
  obtain ⟨sz, hsize, hfinal⟩ := Res.bind_inversion hmake
  simp only [Archi.ptr64, Bool.false_eq_true, if_false] at hfinal
  cases hfinal
  rw [transl_sizeof hlink hsize]
  cases va <;> cases vb <;>
    simp only [sem_add_ptr_long, Archi.ptr64, Bool.false_eq_true, if_false] at hsem
  all_goals try contradiction
  all_goals cases hsem
  all_goals
    apply Csharpminor.EvalExpr.eval_Ebinop hevalA
      (Csharpminor.EvalExpr.eval_Ebinop
        (make_intconst_correct ge (I32.repr (Ctypes.sizeof prog.prog_comp_env ty))
          e le m) (Csharpminor.EvalExpr.eval_Eunop hevalB rfl) rfl)
    rfl

private theorem make_sub_ptr_int_correct
    {ty : Ctypes.type} {si : signedness}
    {a b c : Csharpminor.Expr} {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem} {va vb v : Val}
    (hlink : linkorder cunit prog)
    (hmake : (do
      let sz ← Cshmgen.sizeof cunit.prog_comp_env ty
      if Archi.ptr64 then
        .ok (Csharpminor.Expr.Ebinop .Osubl a
          (.Ebinop .Omull (make_longconst (I64.repr sz))
            (make_longofint b si)))
      else
        .ok (Csharpminor.Expr.Ebinop .Osub a
          (.Ebinop .Omul (make_intconst (I32.repr sz)) b))) = .ok c)
    (hsem : (match va, vb with
      | .Vptr b₁ ofs₁, .Vint n₂ =>
          some (.Vptr b₁ (POfs.sub ofs₁
            (I32.mul (POfs.repr (Ctypes.sizeof prog.prog_comp_env ty))
              (ptrofs_of_int si n₂))))
      | .Vint n₁, .Vint n₂ =>
          if Archi.ptr64 then none else some (.Vint
            (I32.sub n₁ (I32.mul
              (I32.repr (Ctypes.sizeof prog.prog_comp_env ty)) n₂)))
      | .Vlong n₁, .Vint n₂ =>
          if Archi.ptr64 then some (.Vlong
            (I64.sub n₁ (I64.mul
              (I64.repr (Ctypes.sizeof prog.prog_comp_env ty))
              (cast_int_long si n₂)))) else none
      | _, _ => none) = some v)
    (hevalA : Csharpminor.EvalExpr ge e le m a va)
    (hevalB : Csharpminor.EvalExpr ge e le m b vb)
    :
    Csharpminor.EvalExpr ge e le m c v := by
  obtain ⟨sz, hsize, hfinal⟩ := Res.bind_inversion hmake
  simp only [Archi.ptr64, Bool.false_eq_true, if_false] at hfinal
  cases hfinal
  rw [transl_sizeof hlink hsize]
  cases va <;> cases vb <;>
    simp only [Archi.ptr64, Bool.false_eq_true, if_false, ptrofs_of_int_eq] at hsem
  all_goals try contradiction
  all_goals cases hsem
  all_goals
    apply Csharpminor.EvalExpr.eval_Ebinop hevalA
      (Csharpminor.EvalExpr.eval_Ebinop
        (make_intconst_correct ge (I32.repr (Ctypes.sizeof prog.prog_comp_env ty))
          e le m) hevalB rfl)
    rfl

private theorem make_sub_ptr_long_correct
    {ty : Ctypes.type} {a b c : Csharpminor.Expr}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {m : Mem}
    {va vb v : Val} (hlink : linkorder cunit prog)
    (hmake : (do
      let sz ← Cshmgen.sizeof cunit.prog_comp_env ty
      if Archi.ptr64 then
        .ok (Csharpminor.Expr.Ebinop .Osubl a
          (.Ebinop .Omull (make_longconst (I64.repr sz)) b))
      else
        .ok (Csharpminor.Expr.Ebinop .Osub a
          (.Ebinop .Omul (make_intconst (I32.repr sz))
            (.Eunop .Ointoflong b)))) = .ok c)
    (hsem : (match va, vb with
      | .Vptr b₁ ofs₁, .Vlong n₂ =>
          some (.Vptr b₁ (POfs.sub ofs₁
            (I32.mul (POfs.repr (Ctypes.sizeof prog.prog_comp_env ty))
              (POfs.of_int64 n₂))))
      | .Vint n₁, .Vlong n₂ =>
          if Archi.ptr64 then none else some (.Vint
            (I32.sub n₁ (I32.mul
              (I32.repr (Ctypes.sizeof prog.prog_comp_env ty))
              (I32.repr (I64.unsigned n₂)))))
      | .Vlong n₁, .Vlong n₂ =>
          if Archi.ptr64 then some (.Vlong
            (I64.sub n₁ (I64.mul
              (I64.repr (Ctypes.sizeof prog.prog_comp_env ty)) n₂))) else none
      | _, _ => none) = some v)
    (hevalA : Csharpminor.EvalExpr ge e le m a va)
    (hevalB : Csharpminor.EvalExpr ge e le m b vb)
    :
    Csharpminor.EvalExpr ge e le m c v := by
  obtain ⟨sz, hsize, hfinal⟩ := Res.bind_inversion hmake
  simp only [Archi.ptr64, Bool.false_eq_true, if_false] at hfinal
  cases hfinal
  rw [transl_sizeof hlink hsize]
  cases va <;> cases vb <;> simp only [Archi.ptr64, Bool.false_eq_true, if_false] at hsem
  all_goals try contradiction
  all_goals cases hsem
  all_goals
    apply Csharpminor.EvalExpr.eval_Ebinop hevalA
      (Csharpminor.EvalExpr.eval_Ebinop
        (make_intconst_correct ge (I32.repr (Ctypes.sizeof prog.prog_comp_env ty))
          e le m) (Csharpminor.EvalExpr.eval_Eunop hevalB rfl) rfl)
    rfl

theorem make_sub_correct (LINK : linkorder cunit prog) :
    binary_constructor_correct ge (make_sub cunit.prog_comp_env)
      (sem_sub prog.prog_comp_env) := by
  intro a tya b tyb c va vb v e le m hsem hmake hevalA hevalB
  unfold make_sub at hmake
  unfold sem_sub at hsem
  cases hclass : classify_sub tya tyb with
  | sub_case_pi ty si =>
      simp only [hclass] at hmake hsem
      exact make_sub_ptr_int_correct cunit prog ge LINK hmake hsem hevalA hevalB
  | sub_case_pl ty =>
      simp only [hclass] at hmake hsem
      exact make_sub_ptr_long_correct cunit prog ge LINK hmake hsem hevalA hevalB
  | sub_default =>
      simp only [hclass] at hmake hsem
      exact make_binarith_correct ge
        (fun _ x y => some (.Vint (I32.sub x y)))
        (fun _ x y => some (.Vlong (I64.sub x y)))
        (fun x y => some (.Vfloat (Float.sub x y)))
        (fun x y => some (.Vsingle (Float32'.sub x y)))
        .Osub .Osub .Osubf .Osubfs .Osubl .Osubl
        (by intros; rfl) (by intros; rfl) (by intros; rfl)
        (by intros; rfl) (by intros; rfl) (by intros; rfl)
        a tya b tyb c va vb v e le m hsem hmake hevalA hevalB
  | sub_case_pp ty =>
      simp only [hclass] at hmake hsem
      obtain ⟨sz, hsize, hfinal⟩ := Res.bind_inversion hmake
      simp only [Archi.ptr64, Bool.false_eq_true, if_false] at hfinal
      cases hfinal
      rw [transl_sizeof LINK hsize]
      cases va with
      | Vptr b₁ ofs₁ =>
          cases vb with
          | Vptr b₂ ofs₂ =>
              by_cases hblock : b₁ = b₂
              · simp only [if_pos hblock] at hsem
                by_cases hbounds :
                    0 < Ctypes.sizeof prog.prog_comp_env ty ∧
                      Ctypes.sizeof prog.prog_comp_env ty ≤ I32.max_signed
                · simp only [if_pos hbounds] at hsem
                  have hval : v = .Vint
                      (I32.divs (POfs.sub ofs₁ ofs₂)
                        (POfs.repr (Ctypes.sizeof prog.prog_comp_env ty))) := by
                    simpa [Vptrofs, Archi.ptr64, POfs.to_int64_eq] using hsem.symm
                  subst v
                  have hsigned : I32.signed
                      (I32.repr (Ctypes.sizeof prog.prog_comp_env ty)) =
                      Ctypes.sizeof prog.prog_comp_env ty := by
                    apply I32.signed_repr
                    · unfold I32.min_signed
                      omega
                    · exact hbounds.2
                  have hzero : I32.eq
                      (I32.repr (Ctypes.sizeof prog.prog_comp_env ty))
                      I32.zero = false := by
                    cases hz : I32.eq
                        (I32.repr (Ctypes.sizeof prog.prog_comp_env ty))
                        I32.zero with
                    | false => rfl
                    | true =>
                        have heq := I32.same_if_eq _ _ hz
                        rw [heq, I32.signed_zero] at hsigned
                        omega
                  have hmone : I32.eq
                      (I32.repr (Ctypes.sizeof prog.prog_comp_env ty))
                      I32.mone = false := by
                    cases hm : I32.eq
                        (I32.repr (Ctypes.sizeof prog.prog_comp_env ty))
                        I32.mone with
                    | false => rfl
                    | true =>
                        have heq := I32.same_if_eq _ _ hm
                        rw [heq, I32.signed_mone] at hsigned
                        omega
                  have hevalSub : Csharpminor.EvalExpr ge e le m
                      (.Ebinop .Osub a b)
                      (.Vint (POfs.sub ofs₁ ofs₂)) := by
                    apply Csharpminor.EvalExpr.eval_Ebinop hevalA hevalB
                    simp [Cminor.eval_binop, Val.sub, Archi.ptr64,
                      hblock, POfs.to_int64_eq]
                  apply Csharpminor.EvalExpr.eval_Ebinop hevalSub
                    (make_intconst_correct ge
                      (I32.repr (Ctypes.sizeof prog.prog_comp_env ty)) e le m)
                  simp [Cminor.eval_binop, Val.divs, hzero, hmone, POfs.repr]
                · simp [hbounds] at hsem
              · simp [hblock] at hsem
          | _ => simp at hsem
      | _ => cases vb <;> simp at hsem

theorem make_cmp_ptr_correct {cmp : Comparison}
    {e : Csharpminor.env} {le : Csharpminor.temp_env} {m : Mem}
    {a b : Csharpminor.Expr} {va vb v : Val}
    (hsem : cmp_ptr m cmp va vb = some v)
    (hevalA : Csharpminor.EvalExpr ge e le m a va)
    (hevalB : Csharpminor.EvalExpr ge e le m b vb) :
    Csharpminor.EvalExpr ge e le m (make_cmp_ptr cmp a b) v := by
  apply Csharpminor.EvalExpr.eval_Ebinop hevalA hevalB
  simp only [cmp_ptr, Archi.ptr64, Bool.false_eq_true, if_false] at hsem ⊢
  show some (Val.of_optbool _) = _
  cases hb : Val.cmpu_bool (Mem.valid_pointer m) cmp va vb with
  | none => simp [hb] at hsem
  | some r => cases r <;> simpa [hb, Val.of_optbool, Val.of_bool] using hsem

theorem make_ptrofs_of_int_correct {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem} {a : Csharpminor.Expr}
    {i : Int32} (si : signedness)
    (heval : Csharpminor.EvalExpr ge e le m a (.Vint i)) :
    Csharpminor.EvalExpr ge e le m
      (if Archi.ptr64 then make_longofint a si else a)
      (Vptrofs (ptrofs_of_int si i)) := by
  rw [ptrofs_of_int_eq]
  exact heval

theorem make_ptrofs_of_int64_correct {e : Csharpminor.env}
    {le : Csharpminor.temp_env} {m : Mem} {a : Csharpminor.Expr}
    {i : Int64} (heval : Csharpminor.EvalExpr ge e le m a (.Vlong i)) :
    Csharpminor.EvalExpr ge e le m
      (if Archi.ptr64 then a else .Eunop .Ointoflong a)
      (Vptrofs (POfs.of_int64 i)) :=
  Csharpminor.EvalExpr.eval_Eunop heval rfl

theorem make_cmp_correct (cmp : Comparison) :
    binary_constructor_correct ge (make_cmp cmp) (sem_cmp cmp) := by
  intro a tya b tyb c va vb v e le m hsem hmake hevalA hevalB
  unfold make_cmp at hmake
  unfold sem_cmp at hsem
  cases hclass : classify_cmp tya tyb with
  | cmp_case_pp =>
      simp only [hclass] at hmake hsem
      cases hmake
      exact make_cmp_ptr_correct ge hsem hevalA hevalB
  | cmp_case_pi si =>
      simp only [hclass, Archi.ptr64, Bool.false_eq_true, if_false] at hmake hsem
      cases hmake
      cases vb with
      | Vint n =>
          exact make_cmp_ptr_correct ge hsem hevalA
            (make_ptrofs_of_int_correct ge si hevalB)
      | Vptr block ofs => exact make_cmp_ptr_correct ge hsem hevalA hevalB
      | _ => simp at hsem
  | cmp_case_ip si =>
      simp only [hclass, Archi.ptr64, Bool.false_eq_true, if_false] at hmake hsem
      cases hmake
      cases va with
      | Vint n =>
          exact make_cmp_ptr_correct ge hsem
            (make_ptrofs_of_int_correct ge si hevalA) hevalB
      | Vptr block ofs => exact make_cmp_ptr_correct ge hsem hevalA hevalB
      | _ => simp at hsem
  | cmp_case_pl =>
      simp only [hclass, Archi.ptr64, Bool.false_eq_true, if_false] at hmake hsem
      cases hmake
      cases vb with
      | Vlong n =>
          exact make_cmp_ptr_correct ge hsem hevalA
            (make_ptrofs_of_int64_correct ge hevalB)
      | _ => simp at hsem
  | cmp_case_lp =>
      simp only [hclass, Archi.ptr64, Bool.false_eq_true, if_false] at hmake hsem
      cases hmake
      cases va with
      | Vlong n =>
          exact make_cmp_ptr_correct ge hsem
            (make_ptrofs_of_int64_correct ge hevalA) hevalB
      | _ => simp at hsem
  | cmp_default =>
      simp only [hclass] at hmake hsem
      exact make_binarith_correct ge
        (fun sg x y => some (Val.of_bool (match sg with
          | .Signed => I32.cmp cmp x y | .Unsigned => I32.cmpu cmp x y)))
        (fun sg x y => some (Val.of_bool (match sg with
          | .Signed => I64.cmp cmp x y | .Unsigned => I64.cmpu cmp x y)))
        (fun x y => some (Val.of_bool (Float.cmp cmp x y)))
        (fun x y => some (Val.of_bool (Float32'.cmp cmp x y)))
        (.Ocmp cmp) (.Ocmpu cmp) (.Ocmpf cmp) (.Ocmpfs cmp)
        (.Ocmpl cmp) (.Ocmplu cmp)
        (by
          intro x y m
          simp [Cminor.eval_binop, Val.cmp, Val.cmp_bool]
          cases I32.cmp cmp x y <;> rfl)
        (by
          intro x y m
          simp [Cminor.eval_binop, Val.cmpu, Val.cmpu_bool]
          cases I32.cmpu cmp x y <;> rfl)
        (by intros; rfl) (by intros; rfl)
        (by
          intro x y m
          simp [Cminor.eval_binop, Val.cmpf, Val.cmpf_bool]
          cases Float.cmp cmp x y <;> rfl)
        (by
          intro x y m
          simp [Cminor.eval_binop, Val.cmpfs, Val.cmpfs_bool]
          cases Float32'.cmp cmp x y <;> rfl)
        a tya b tyb c va vb v e le m hsem hmake hevalA hevalB
