/-
  LCC — Lean C Compiler
  Cygwin positional slot layout and correctness after register homing.
-/
import LCC.X86.Win64
import LCC.X86_32.LowerProof

namespace LCC.X86_64.Win64

open X86_32 (Scalar State Stack)

theorem padded_types (vs : List Scalar) (pads : List Int32) :
    (padded vs pads).map Scalar.typ = types (vs.map Scalar.typ) := by
  induction vs generalizing pads with
  | nil => rfl
  | cons v vs ih =>
    cases v <;> simp [padded, Scalar.typ, types, slot_typesize, ih]

theorem padded_length (vs : List Scalar) (pads : List Int32) :
    (X86_32.pack (padded vs pads)).length = 2 * vs.length := by
  induction vs generalizing pads with
  | nil => rfl
  | cons v vs ih =>
    unfold X86_32.pack at *
    cases v <;> simp [padded, Scalar.typ, Scalar.encode, slot_typesize, ih] <;> omega

/-- The padding words have no effect on any Cminor variable, even with
    duplicate identifiers in the original parameter list. -/
theorem padded_env (xs : List Ident) (vs : List Scalar) (pads : List Int32)
    (h : xs.length = vs.length) :
    Cminor.set_params ((padded vs pads).map Scalar.val) (ids xs (vs.map Scalar.typ)) =
    Cminor.set_params (vs.map Scalar.val) xs := by
  induction xs generalizing vs pads with
  | nil => rfl
  | cons x xs ih =>
    cases vs with
    | nil => simp at h
    | cons v vs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      cases v <;> simp [ids, padded, Scalar.typ, slot_typesize, Cminor.set_params,
        PTree.set2, ih vs pads.tail h]

/-- Placement is checked against CompCert's Win64 register-assignment
    algorithm before executing the body. -/
theorem compile_spec {f : Cminor.Function} {g : Function} (h : compile f = some g) :
    f.fn_params.length = f.fn_sig.sig_args.length ∧
    f.fn_sig.sig_args.all X86_32.scalarType = true ∧
    f.fn_vars = [] ∧ f.fn_stackspace = 0 ∧
    g.signature = f.fn_sig ∧ home f.fn_sig = some g.stores ∧
    g.body.all X86_32.Insn.encodable = true ∧
    ∃ e, f.fn_body = .Sreturn (some e) ∧
      X86_32.lower (ids f.fn_params (proj_sig_args f.fn_sig))
        (types (proj_sig_args f.fn_sig)) 2 e = some (proj_sig_res f.fn_sig, g.body) := by
  unfold compile guard at h
  split at h <;> try contradiction
  rename_i acc
  dsimp only [pure, Pure.pure, bind, Bind.bind, Option.bind] at h
  split at h <;> try contradiction
  rename_i e he
  split at h <;> try contradiction
  rename_i stores hs
  dsimp only at h
  split at h <;> try contradiction
  rename_i pair hp
  rcases pair with ⟨t, body⟩
  dsimp only at h
  split at h <;> try contradiction
  rename_i ht
  split at ht <;> try contradiction
  rename_i hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨rfl, hc⟩ := hv
  obtain rfl := Option.some.inj h
  simp only [accepted, Bool.and_eq_true, beq_iff_eq] at acc
  obtain ⟨⟨⟨⟨⟨_, ha⟩, _⟩, hn⟩, hl⟩, hz⟩ := acc
  exact ⟨hn, ha, by simpa using hl, hz, rfl, hs, hc, e, he, hp⟩

/-- Return values of the concrete body registers before ret. In the long
    case this is the 64-bit shift/or of zero-extended low and high halves. -/
def result (t : Typ) (s : State) : Val :=
  match t with
  | .Tlong => .Vlong ((s.dx.setWidth 64 <<< (32 : Nat)) ||| s.ax.setWidth 64)
  | .Tsingle | .Tfloat => s.xmm0
  | _ => .Vint s.ax

theorem result_correct {v : Scalar} {s : State} (h : X86_32.holds s v) :
    result v.typ s = v.val := by
  cases v with
  | int x => exact congrArg Val.Vint h
  | long x =>
    change s.ax = I64.loword x ∧ s.dx = I64.hiword x at h
    change Val.Vlong (I64.ofwords s.dx s.ax) = Val.Vlong x
    rw [h.1, h.2, I64.ofwords_recompose]
  | single x | double x => exact h

private theorem projection (ts : List Xtype) (ht : ts.all X86_32.scalarType = true) :
    ts.map proj_xtype = ts.map X86_32.proj_xtype := by
  apply List.map_congr_left
  intro t hm
  have hs := List.all_eq_true.mp ht t hm
  cases t <;> first | rfl | contradiction

/-- Correctness for accepted Win64 scalar leaves at the body boundary.
    The precondition explicitly starts after register arguments have been
    copied into shadow space. All upper padding bits and the stack suffix
    are arbitrary. The target here is the word-stack model, not COFF. -/
theorem body_correct [ExternalCalls] {f : Cminor.Function} {g : Function}
    (h : compile f = some g) (ge : Cminor.genv) (m : Mem) (k : Cminor.Cont)
    (args : List Scalar) (ha : args.map Scalar.typ = proj_sig_args f.fn_sig)
    (s : State) (pads : List Int32) (ra : Int64) (tail : Stack)
    (hs : s.stack = homeStack args pads ra tail) :
    ∃ (mid : Cminor.State) (m' : Mem) (s' : State),
      Cminor.Step ge (.Callstate (.Internal f) (args.map Scalar.val) k m) E0 mid ∧
      Cminor.Step ge mid E0 (.Returnstate (result (proj_sig_res g.signature) s')
        (Cminor.call_cont k) m') ∧
      X86_32.exec g.body s = some s' ∧ s'.stack = s.stack := by
  obtain ⟨hn, ht, hv, hz, hg, _, _, e, he, hl⟩ := compile_spec h
  have hlen := congrArg List.length ha
  simp only [proj_sig_args, List.length_map] at hlen
  obtain ⟨⟨m₁, b⟩, hm⟩ : ∃ p, Mem.alloc m 0 f.fn_stackspace = p := ⟨_, rfl⟩
  obtain ⟨m', hf⟩ := Mem.range_perm_free m₁ b 0 f.fn_stackspace (by intro ofs hi; omega)
  rw [← ha, ← padded_types args pads] at hl
  obtain ⟨v, hev, hty, s', hex, hse, hold⟩ :=
    X86_32.lower_correct ge (.Vptr b POfs.zero) m₁ _ (padded args pads) tail e
      (s := s) (n := 2) (by rw [hs]; rfl) hl
  rw [padded_env _ _ _ (hn.trans hlen.symm)] at hev
  refine ⟨.State f (.Sreturn (some e)) k (.Vptr b POfs.zero)
    (Cminor.set_params (args.map Scalar.val) f.fn_params) m₁, m', s', ?_, ?_, hex, hse⟩
  · rw [← he]
    exact .step_internal_function _ _ _ _ _ _ _
      (X86_32.scalars_argtype ht (ha.trans (projection _ ht))) hm (by rw [hv]; rfl)
  · rw [hg, ← hty, result_correct hold]
    exact .step_return_1 _ _ _ _ _ _ _ _ hev hf

end LCC.X86_64.Win64
