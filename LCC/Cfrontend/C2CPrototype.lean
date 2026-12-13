/-
  The initial environment used by the driver consists of typedefs and
  external function prototypes. Translation of these signatures never
  emits a variable, changes flags or introduces a literal cache entry.
-/
import LCC.Cfrontend.C2CDirectProgram

namespace LCC.Cfrontend.C2CProof.Direct
open Cparser Ctypes Csyntax C2C.Proof

/-- The simple scalar, pointer and void types used by builtin prototypes. -/
def simpleType : C.typ → Bool
  | .TVoid _ | .TInt _ _ | .TFloat .FFloat _ | .TFloat .FDouble _ => true
  | .TPtr t _ => simpleType t
  | _ => false

def prototype : C.globdecl → Bool
  | ⟨.Gtypedef .., _⟩ => true
  | ⟨.Gdecl (.mk .Storage_extern _ (.TFun ret (some args) _ _) none), _⟩ =>
      simpleType ret && args.all (fun x => simpleType x.2)
  | _ => false

theorem simple_noncomposite {t : C.typ} (env : Env.t) (h : simpleType t) :
    Cutil.is_composite_type env t = false := by
  cases t <;> first | rfl | contradiction

theorem simple_convert (env : Env.t) (t : C.typ) (h : simpleType t) (n : Nat)
    (hn : typeNodes t ≤ n) : ∃ x, typeWorker n env t none = pure x := by
  cases n with
  | zero =>
    cases t <;> contradiction
  | succ n =>
    cases t <;> try contradiction
    case TPtr t a =>
      have step : typeNodes (.TPtr t a) = typeNodes t + 1 := rfl
      obtain ⟨x, hx⟩ := simple_convert env t h n (by omega)
      change ∃ y, (do return Ctypes.type.Tpointer (← typeWorker n env t none) (C2C.convertAttr a) : C2C.C2CM _) = pure y
      rw [hx]
      exact ⟨_, rfl⟩
    case TFloat k a => cases k <;> first | contradiction | exact ⟨_, rfl⟩
    all_goals exact ⟨_, rfl⟩
termination_by n

theorem simple_params (env : Env.t) (args : List (C.ident × C.typ))
    (h : args.all (fun x => simpleType x.2)) (n : Nat) (hn : paramNodes args ≤ n) :
    ∃ xs, paramWorker n env args = pure xs := by
  cases n with
  | zero =>
    cases args with
    | nil => contradiction
    | cons x xs =>
      have he : paramNodes (x :: xs) = typeNodes x.2 + paramNodes xs + 1 := rfl
      omega
  | succ n =>
    cases args with
    | nil => exact ⟨_, rfl⟩
    | cons x xs =>
      have he : paramNodes (x :: xs) = typeNodes x.2 + paramNodes xs + 1 := rfl
      simp only [List.all_cons, Bool.and_eq_true] at h
      obtain ⟨v, hv⟩ := simple_convert env x.2 h.1 n (by omega)
      obtain ⟨vs, hvs⟩ := simple_params env xs h.2 n (by omega)
      change ∃ y, (do return (← typeWorker n env x.2 none) :: (← paramWorker n env xs)
        : C2C.C2CM _) = pure y
      rw [hv, hvs]
      exact ⟨_, rfl⟩
termination_by n

private theorem simple_arguments (env : Env.t) (args : List (C.ident × C.typ))
    (h : args.all (fun x => simpleType x.2)) :
    args.forM (fun x => C2C.checkArgumentType env x.2) = pure () := by
  induction args with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have he : C2C.checkArgumentType env x.2 = pure () := by
      simp [C2C.checkArgumentType, simple_noncomposite env h.1]
      rfl
    change (C2C.checkArgumentType env x.2 >>= fun _ =>
      xs.forM (fun y => C2C.checkArgumentType env y.2)) = _
    rw [he, ih h.2]
    rfl

theorem simple_function (env : Env.t) (ret : C.typ) (args : List (C.ident × C.typ))
    (va : Bool) (attr : C.attributes) (hr : simpleType ret)
    (ha : args.all (fun x => simpleType x.2)) :
    ∃ x xs cc, C2C.convertTyp env (.TFun ret (some args) va attr) =
      pure (.Tfunction xs x cc) := by
  obtain ⟨n, hn, he⟩ := convertTyp_eq env (.TFun ret (some args) va attr)
  have he' : typeNodes (.TFun ret (some args) va attr) =
      typeNodes ret + paramNodes args + 1 := rfl
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨x, hx⟩ := simple_convert env ret hr n (by omega)
    obtain ⟨xs, hxs⟩ := simple_params env args ha n (by omega)
    have hc : C2C.checkFunctionType env ret (some args) = pure () := by
      have hc' : C2C.checkResultType env ret = pure () := by
        simp [C2C.checkResultType, simple_noncomposite env hr]
        rfl
      unfold C2C.checkFunctionType
      rw [hc']
      exact simple_arguments env args ha
    refine ⟨x, xs, C2C.convertCallconv ret (some args) va attr, ?_⟩
    rw [he]
    change (do
      C2C.checkFunctionType env ret (some args)
      let ys ← paramWorker n env args
      let y ← typeWorker n env ret none
      pure (Ctypes.type.Tfunction ys y (C2C.convertCallconv ret (some args) va attr))
      : C2C.C2CM _) = _
    rw [hc, hxs, hx]
    rfl

theorem convertFundecl_simple (env : Env.t) (name : C.ident)
    (ret : C.typ) (args : List (C.ident × C.typ)) (va : Bool) (attr : C.attributes)
    (hr : simpleType ret) (ha : args.all (fun x => simpleType x.2))
    (st : C2C.State) (d : Diagnostics.DiagState) :
    ∃ id f, C2C.convertFundecl env
      (.mk .Storage_extern name (.TFun ret (some args) va attr) none) st d =
        .ok (((id, .Gfun f), { st with atoms := (Atoms.intern_string st.atoms name.name).2 }), d) := by
  obtain ⟨x, xs, cc, hx⟩ := simple_function env ret args va attr hr ha
  unfold C2C.convertFundecl
  dsimp only [C.decl.ty, C.decl.id]
  rw [hx]
  exact ⟨_, _, rfl⟩

end LCC.Cfrontend.C2CProof.Direct
