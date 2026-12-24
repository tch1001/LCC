import LCC.Driver.Complements
import LCC.Driver.CompilerTrace
import Lean.Elab.Command

/-!
  The production theorem after round 3.

  Round 3 gave `Mach.Step` a class `Mach.Origin` with a default instance
  `Mach.Origin.null`, and extra premises that are guarded by `Origin.strict`.

  1. `LCC.Mach.Old` below is the text of `parent_sp`, `Step` and `semantics` of
     `LCC/Backend/Mach.lean` at commit fd4977a (before round 3), unchanged.
     (`reglist` is private in that file; its definition is repeated here.)
     `step_iff` and `semantics_eq` prove that the Mach semantics at the default
     instance is that old semantics.
  2. `#statement_closure` computes the constants that the *statements* of the
     five principal theorems depend on (their types, and the definitions these
     mention, but no proofs), and fails if one of them is a declaration that
     round 3 changed or added in a file of the proof closure.

  Run with `lake env lean tests/MachOrigin.lean`.
-/

namespace LCC
namespace Mach
namespace Old

private def reglist (rs : regset) (rl : List mreg) : List Val :=
  rl.map rs

/-- `Mach.parent_sp`. -/
def parent_sp : List Stackframe → Val
  | [] => Vnullptr
  | .Stackframe _ sp _ _ :: _ => sp


/-! ## Small-step semantics -/

/-- `Mach.step`. -/
inductive Step [ExternalCalls]
    (return_address_offset : Function → code → Ptrofs → Prop)
    (ge : genv) : State → Trace → State → Prop where
  | exec_Mlabel (s f sp lbl c rs m) :
      Step return_address_offset ge
        (.State s f sp (.Mlabel lbl :: c) rs m) E0
        (.State s f sp c rs m)
  | exec_Mgetstack (s f sp ofs ty dst c rs m v)
      (hload : load_stack m sp ty ofs = some v) :
      Step return_address_offset ge
        (.State s f sp (.Mgetstack ofs ty dst :: c) rs m) E0
        (.State s f sp c (Regmap.set dst v rs) m)
  | exec_Msetstack (s f sp src ofs ty c rs m m' rs')
      (hstore : store_stack m sp ty ofs (rs src) = some m')
      (hrs : rs' = undef_regs (destroyed_by_setstack ty) rs) :
      Step return_address_offset ge
        (.State s f sp (.Msetstack src ofs ty :: c) rs m) E0
        (.State s f sp c rs' m')
  | exec_Mgetparam (s fb f sp ofs ty dst c rs m v rs')
      (hfun : Genv.find_funct_ptr ge fb = some (.Internal f))
      (hlink : load_stack m sp Tptr f.fn_link_ofs = some (parent_sp s))
      (hload : load_stack m (parent_sp s) ty ofs = some v)
      (hrs : rs' = Regmap.set dst v
        (Regmap.set temp_for_parent_frame .Vundef rs)) :
      Step return_address_offset ge
        (.State s fb sp (.Mgetparam ofs ty dst :: c) rs m) E0
        (.State s fb sp c rs' m)
  | exec_Mop (s f sp op args res c rs m v rs')
      (heval : eval_operation ge sp op (reglist rs args) m = some v)
      (hrs : rs' = Regmap.set res v (undef_regs (destroyed_by_op op) rs)) :
      Step return_address_offset ge
        (.State s f sp (.Mop op args res :: c) rs m) E0
        (.State s f sp c rs' m)
  | exec_Mload (s f sp chunk addr args dst c rs m a v rs')
      (haddr : eval_addressing ge sp addr (reglist rs args) = some a)
      (hload : Mem.loadv chunk m a = some v)
      (hrs : rs' = Regmap.set dst v
        (undef_regs (destroyed_by_load chunk addr) rs)) :
      Step return_address_offset ge
        (.State s f sp (.Mload chunk addr args dst :: c) rs m) E0
        (.State s f sp c rs' m)
  | exec_Mstore (s f sp chunk addr args src c rs m m' a rs')
      (haddr : eval_addressing ge sp addr (reglist rs args) = some a)
      (hstore : Mem.storev chunk m a (rs src) = some m')
      (hrs : rs' = undef_regs (destroyed_by_store chunk addr) rs) :
      Step return_address_offset ge
        (.State s f sp (.Mstore chunk addr args src :: c) rs m) E0
        (.State s f sp c rs' m')
  | exec_Mcall (s fb sp sig ros c rs m f f' ra)
      (hfind : find_function_ptr ge ros rs = some f')
      (hfun : Genv.find_funct_ptr ge fb = some (.Internal f))
      (hra : return_address_offset f c ra) :
      Step return_address_offset ge
        (.State s fb sp (.Mcall sig ros :: c) rs m) E0
        (.Callstate (.Stackframe fb sp (.Vptr fb ra) c :: s) f' rs m)
  | exec_Mtailcall (s fb stackBlock stackOfs sig ros c rs m f f' m')
      (hfind : find_function_ptr ge ros rs = some f')
      (hfun : Genv.find_funct_ptr ge fb = some (.Internal f))
      (hlink : load_stack m (.Vptr stackBlock stackOfs) Tptr f.fn_link_ofs =
        some (parent_sp s))
      (hretaddr : load_stack m (.Vptr stackBlock stackOfs) Tptr
        f.fn_retaddr_ofs = some (parent_ra s))
      (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m') :
      Step return_address_offset ge
        (.State s fb (.Vptr stackBlock stackOfs)
          (.Mtailcall sig ros :: c) rs m) E0
        (.Callstate s f' rs m')
  | exec_Mbuiltin (s f sp rs m ef args res c vargs t vres rs' m')
      (hargs : EvalBuiltinArgs (Genv.to_senv ge) rs sp m args vargs)
      (hext : external_call ef (Genv.to_senv ge) vargs m t vres m')
      (hrs : rs' = set_res res vres
        (undef_regs (destroyed_by_builtin ef) rs)) :
      Step return_address_offset ge
        (.State s f sp (.Mbuiltin ef args res :: c) rs m) t
        (.State s f sp c rs' m')
  | exec_Mgoto (s fb f sp lbl c rs m c')
      (hfun : Genv.find_funct_ptr ge fb = some (.Internal f))
      (hfind : find_label lbl f.fn_code = some c') :
      Step return_address_offset ge
        (.State s fb sp (.Mgoto lbl :: c) rs m) E0
        (.State s fb sp c' rs m)
  | exec_Mcond_true (s fb f sp cond args lbl c rs m c' rs')
      (heval : eval_condition cond (reglist rs args) m = some true)
      (hfun : Genv.find_funct_ptr ge fb = some (.Internal f))
      (hfind : find_label lbl f.fn_code = some c')
      (hrs : rs' = undef_regs (destroyed_by_cond cond) rs) :
      Step return_address_offset ge
        (.State s fb sp (.Mcond cond args lbl :: c) rs m) E0
        (.State s fb sp c' rs' m)
  | exec_Mcond_false (s f sp cond args lbl c rs m rs')
      (heval : eval_condition cond (reglist rs args) m = some false)
      (hrs : rs' = undef_regs (destroyed_by_cond cond) rs) :
      Step return_address_offset ge
        (.State s f sp (.Mcond cond args lbl :: c) rs m) E0
        (.State s f sp c rs' m)
  | exec_Mjumptable (s fb f sp arg table c rs m n lbl c' rs')
      (harg : rs arg = .Vint n)
      (hnth : list_nth_z table (I32.unsigned n) = some lbl)
      (hfun : Genv.find_funct_ptr ge fb = some (.Internal f))
      (hfind : find_label lbl f.fn_code = some c')
      (hrs : rs' = undef_regs destroyed_by_jumptable rs) :
      Step return_address_offset ge
        (.State s fb sp (.Mjumptable arg table :: c) rs m) E0
        (.State s fb sp c' rs' m)
  | exec_Mreturn (s fb stackBlock stackOfs c rs m f m')
      (hfun : Genv.find_funct_ptr ge fb = some (.Internal f))
      (hlink : load_stack m (.Vptr stackBlock stackOfs) Tptr f.fn_link_ofs =
        some (parent_sp s))
      (hretaddr : load_stack m (.Vptr stackBlock stackOfs) Tptr
        f.fn_retaddr_ofs = some (parent_ra s))
      (hfree : Mem.free m stackBlock 0 f.fn_stacksize = some m') :
      Step return_address_offset ge
        (.State s fb (.Vptr stackBlock stackOfs) (.Mreturn :: c) rs m) E0
        (.Returnstate s rs m')
  | exec_function_internal (s fb rs m f m₁ m₂ m₃ stackBlock rs')
      (hfun : Genv.find_funct_ptr ge fb = some (.Internal f))
      (halloc : Mem.alloc m 0 f.fn_stacksize = (m₁, stackBlock))
      (hlink : store_stack m₁ (.Vptr stackBlock POfs.zero) Tptr
        f.fn_link_ofs (parent_sp s) = some m₂)
      (hretaddr : store_stack m₂ (.Vptr stackBlock POfs.zero) Tptr
        f.fn_retaddr_ofs (parent_ra s) = some m₃)
      (hrs : rs' = undef_regs destroyed_at_function_entry rs) :
      Step return_address_offset ge (.Callstate s fb rs m) E0
        (.State s fb (.Vptr stackBlock POfs.zero) f.fn_code rs' m₃)
  | exec_function_external (s fb rs m t rs' ef args result m')
      (hfun : Genv.find_funct_ptr ge fb = some (.External ef))
      (hargs : extcall_arguments rs m (parent_sp s) (ef_sig ef) args)
      (hext : external_call ef (Genv.to_senv ge) args m t result m')
      (hrs : rs' = set_pair (loc_result (ef_sig ef)) result
        (undef_caller_save_regs rs)) :
      Step return_address_offset ge (.Callstate s fb rs m) t
        (.Returnstate s rs' m')
  | exec_return (s f sp ra c rs m) :
      Step return_address_offset ge
        (.Returnstate (.Stackframe f sp ra c :: s) rs m) E0
        (.State s f sp c rs m)


/-- `Mach.semantics`. -/
def semantics [ExternalCalls]
    (return_address_offset : Function → code → Ptrofs → Prop)
    (p : program) : Smallstep.Semantics :=
  Smallstep.Semantics.ofGenv (Step return_address_offset)
    (InitialState p) FinalState (Genv.globalenv p)


end Old

theorem Old.parent_sp_eq (s : List Stackframe) : @Mach.parent_sp Origin.null s = Old.parent_sp s := by
  cases s with
  | nil => rfl
  | cons a s => cases a; rfl

/-- At the default instance, a step of today's Mach semantics is a step of the
    semantics before round 3, and conversely. -/
theorem Old.step_iff [ExternalCalls] (rao : Function → code → Ptrofs → Prop) (ge : genv)
    (s : State) (t : Trace) (s' : State) :
    @Mach.Step _ Origin.null rao ge s t s' ↔ Old.Step rao ge s t s' := by
  constructor
  · intro h
    cases h with
    | exec_Mlabel s f sp lbl c rs m =>
        exact .exec_Mlabel s f sp lbl c rs m 
    | exec_Mgetstack s f sp ofs ty dst c rs m v hload =>
        exact .exec_Mgetstack s f sp ofs ty dst c rs m v (by first | exact hload | (rw [← Old.parent_sp_eq]; exact hload) | (rw [← Old.parent_sp_eq] at hload; exact hload))
    | exec_Msetstack s f sp src ofs ty c rs m m' rs' hstore hrs =>
        exact .exec_Msetstack s f sp src ofs ty c rs m m' rs' (by first | exact hstore | (rw [← Old.parent_sp_eq]; exact hstore) | (rw [← Old.parent_sp_eq] at hstore; exact hstore)) (by first | exact hrs | (rw [← Old.parent_sp_eq]; exact hrs) | (rw [← Old.parent_sp_eq] at hrs; exact hrs))
    | exec_Mgetparam s fb f sp ofs ty dst c rs m v rs' hfun hlink hload hrs =>
        exact .exec_Mgetparam s fb f sp ofs ty dst c rs m v rs' (by first | exact hfun | (rw [← Old.parent_sp_eq]; exact hfun) | (rw [← Old.parent_sp_eq] at hfun; exact hfun)) (by first | exact hlink | (rw [← Old.parent_sp_eq]; exact hlink) | (rw [← Old.parent_sp_eq] at hlink; exact hlink)) (by first | exact hload | (rw [← Old.parent_sp_eq]; exact hload) | (rw [← Old.parent_sp_eq] at hload; exact hload)) (by first | exact hrs | (rw [← Old.parent_sp_eq]; exact hrs) | (rw [← Old.parent_sp_eq] at hrs; exact hrs))
    | exec_Mop s f sp op args res c rs m v rs' heval hrs =>
        exact .exec_Mop s f sp op args res c rs m v rs' (by first | exact heval | (rw [← Old.parent_sp_eq]; exact heval) | (rw [← Old.parent_sp_eq] at heval; exact heval)) (by first | exact hrs | (rw [← Old.parent_sp_eq]; exact hrs) | (rw [← Old.parent_sp_eq] at hrs; exact hrs))
    | exec_Mload s f sp chunk addr args dst c rs m a v rs' haddr hload hrs =>
        exact .exec_Mload s f sp chunk addr args dst c rs m a v rs' (by first | exact haddr | (rw [← Old.parent_sp_eq]; exact haddr) | (rw [← Old.parent_sp_eq] at haddr; exact haddr)) (by first | exact hload | (rw [← Old.parent_sp_eq]; exact hload) | (rw [← Old.parent_sp_eq] at hload; exact hload)) (by first | exact hrs | (rw [← Old.parent_sp_eq]; exact hrs) | (rw [← Old.parent_sp_eq] at hrs; exact hrs))
    | exec_Mstore s f sp chunk addr args src c rs m m' a rs' haddr hstore hrs =>
        exact .exec_Mstore s f sp chunk addr args src c rs m m' a rs' (by first | exact haddr | (rw [← Old.parent_sp_eq]; exact haddr) | (rw [← Old.parent_sp_eq] at haddr; exact haddr)) (by first | exact hstore | (rw [← Old.parent_sp_eq]; exact hstore) | (rw [← Old.parent_sp_eq] at hstore; exact hstore)) (by first | exact hrs | (rw [← Old.parent_sp_eq]; exact hrs) | (rw [← Old.parent_sp_eq] at hrs; exact hrs))
    | exec_Mcall s fb sp sig ros c rs m f f' ra hfind hfun hra hsig =>
        exact .exec_Mcall s fb sp sig ros c rs m f f' ra (by first | exact hfind | (rw [← Old.parent_sp_eq]; exact hfind) | (rw [← Old.parent_sp_eq] at hfind; exact hfind)) (by first | exact hfun | (rw [← Old.parent_sp_eq]; exact hfun) | (rw [← Old.parent_sp_eq] at hfun; exact hfun)) (by first | exact hra | (rw [← Old.parent_sp_eq]; exact hra) | (rw [← Old.parent_sp_eq] at hra; exact hra))
    | exec_Mtailcall s fb stackBlock stackOfs sig ros c rs m f f' m' hfind hfun hlink hretaddr hslot hfree hsig =>
        exact .exec_Mtailcall s fb stackBlock stackOfs sig ros c rs m f f' m' (by first | exact hfind | (rw [← Old.parent_sp_eq]; exact hfind) | (rw [← Old.parent_sp_eq] at hfind; exact hfind)) (by first | exact hfun | (rw [← Old.parent_sp_eq]; exact hfun) | (rw [← Old.parent_sp_eq] at hfun; exact hfun)) (by first | exact hlink | (rw [← Old.parent_sp_eq]; exact hlink) | (rw [← Old.parent_sp_eq] at hlink; exact hlink)) (by first | exact hretaddr | (rw [← Old.parent_sp_eq]; exact hretaddr) | (rw [← Old.parent_sp_eq] at hretaddr; exact hretaddr)) (by first | exact hfree | (rw [← Old.parent_sp_eq]; exact hfree) | (rw [← Old.parent_sp_eq] at hfree; exact hfree))
    | exec_Mbuiltin s f sp rs m ef args res c vargs t vres rs' m' hargs hext hrs =>
        exact .exec_Mbuiltin s f sp rs m ef args res c vargs t vres rs' m' (by first | exact hargs | (rw [← Old.parent_sp_eq]; exact hargs) | (rw [← Old.parent_sp_eq] at hargs; exact hargs)) (by first | exact hext | (rw [← Old.parent_sp_eq]; exact hext) | (rw [← Old.parent_sp_eq] at hext; exact hext)) (by first | exact hrs | (rw [← Old.parent_sp_eq]; exact hrs) | (rw [← Old.parent_sp_eq] at hrs; exact hrs))
    | exec_Mgoto s fb f sp lbl c rs m c' hfun hfind =>
        exact .exec_Mgoto s fb f sp lbl c rs m c' (by first | exact hfun | (rw [← Old.parent_sp_eq]; exact hfun) | (rw [← Old.parent_sp_eq] at hfun; exact hfun)) (by first | exact hfind | (rw [← Old.parent_sp_eq]; exact hfind) | (rw [← Old.parent_sp_eq] at hfind; exact hfind))
    | exec_Mcond_true s fb f sp cond args lbl c rs m c' rs' heval hfun hfind hrs =>
        exact .exec_Mcond_true s fb f sp cond args lbl c rs m c' rs' (by first | exact heval | (rw [← Old.parent_sp_eq]; exact heval) | (rw [← Old.parent_sp_eq] at heval; exact heval)) (by first | exact hfun | (rw [← Old.parent_sp_eq]; exact hfun) | (rw [← Old.parent_sp_eq] at hfun; exact hfun)) (by first | exact hfind | (rw [← Old.parent_sp_eq]; exact hfind) | (rw [← Old.parent_sp_eq] at hfind; exact hfind)) (by first | exact hrs | (rw [← Old.parent_sp_eq]; exact hrs) | (rw [← Old.parent_sp_eq] at hrs; exact hrs))
    | exec_Mcond_false s f sp cond args lbl c rs m rs' heval hrs =>
        exact .exec_Mcond_false s f sp cond args lbl c rs m rs' (by first | exact heval | (rw [← Old.parent_sp_eq]; exact heval) | (rw [← Old.parent_sp_eq] at heval; exact heval)) (by first | exact hrs | (rw [← Old.parent_sp_eq]; exact hrs) | (rw [← Old.parent_sp_eq] at hrs; exact hrs))
    | exec_Mjumptable s fb f sp arg table c rs m n lbl c' rs' harg hnth hfun hfind hrs =>
        exact .exec_Mjumptable s fb f sp arg table c rs m n lbl c' rs' (by first | exact harg | (rw [← Old.parent_sp_eq]; exact harg) | (rw [← Old.parent_sp_eq] at harg; exact harg)) (by first | exact hnth | (rw [← Old.parent_sp_eq]; exact hnth) | (rw [← Old.parent_sp_eq] at hnth; exact hnth)) (by first | exact hfun | (rw [← Old.parent_sp_eq]; exact hfun) | (rw [← Old.parent_sp_eq] at hfun; exact hfun)) (by first | exact hfind | (rw [← Old.parent_sp_eq]; exact hfind) | (rw [← Old.parent_sp_eq] at hfind; exact hfind)) (by first | exact hrs | (rw [← Old.parent_sp_eq]; exact hrs) | (rw [← Old.parent_sp_eq] at hrs; exact hrs))
    | exec_Mreturn s fb stackBlock stackOfs c rs m f m' hfun hlink hretaddr hslot hfree =>
        exact .exec_Mreturn s fb stackBlock stackOfs c rs m f m' (by first | exact hfun | (rw [← Old.parent_sp_eq]; exact hfun) | (rw [← Old.parent_sp_eq] at hfun; exact hfun)) (by first | exact hlink | (rw [← Old.parent_sp_eq]; exact hlink) | (rw [← Old.parent_sp_eq] at hlink; exact hlink)) (by first | exact hretaddr | (rw [← Old.parent_sp_eq]; exact hretaddr) | (rw [← Old.parent_sp_eq] at hretaddr; exact hretaddr)) (by first | exact hfree | (rw [← Old.parent_sp_eq]; exact hfree) | (rw [← Old.parent_sp_eq] at hfree; exact hfree))
    | exec_function_internal s fb rs m f m₁ m₂ m₃ stackBlock rs' hfun halloc hlink hretaddr hrs =>
        exact .exec_function_internal s fb rs m f m₁ m₂ m₃ stackBlock rs' (by first | exact hfun | (rw [← Old.parent_sp_eq]; exact hfun) | (rw [← Old.parent_sp_eq] at hfun; exact hfun)) (by first | exact halloc | (rw [← Old.parent_sp_eq]; exact halloc) | (rw [← Old.parent_sp_eq] at halloc; exact halloc)) (by first | exact hlink | (rw [← Old.parent_sp_eq]; exact hlink) | (rw [← Old.parent_sp_eq] at hlink; exact hlink)) (by first | exact hretaddr | (rw [← Old.parent_sp_eq]; exact hretaddr) | (rw [← Old.parent_sp_eq] at hretaddr; exact hretaddr)) (by first | exact hrs | (rw [← Old.parent_sp_eq]; exact hrs) | (rw [← Old.parent_sp_eq] at hrs; exact hrs))
    | exec_function_external s fb rs m t rs' ef args result m' hfun hargs hext hbelow hstrict hrs =>
        exact .exec_function_external s fb rs m t rs' ef args result m' (by first | exact hfun | (rw [← Old.parent_sp_eq]; exact hfun) | (rw [← Old.parent_sp_eq] at hfun; exact hfun)) (by first | exact hargs | (rw [← Old.parent_sp_eq]; exact hargs) | (rw [← Old.parent_sp_eq] at hargs; exact hargs)) (by first | exact hext | (rw [← Old.parent_sp_eq]; exact hext) | (rw [← Old.parent_sp_eq] at hext; exact hext)) (by first | exact hrs | (rw [← Old.parent_sp_eq]; exact hrs) | (rw [← Old.parent_sp_eq] at hrs; exact hrs))
    | exec_return s f sp ra c rs m =>
        exact .exec_return s f sp ra c rs m 
  · intro h
    cases h with
    | exec_Mlabel s f sp lbl c rs m =>
        exact .exec_Mlabel s f sp lbl c rs m 
    | exec_Mgetstack s f sp ofs ty dst c rs m v hload =>
        exact .exec_Mgetstack s f sp ofs ty dst c rs m v (by first | exact hload | (rw [Old.parent_sp_eq]; exact hload) | (rw [Old.parent_sp_eq] at hload; exact hload))
    | exec_Msetstack s f sp src ofs ty c rs m m' rs' hstore hrs =>
        exact .exec_Msetstack s f sp src ofs ty c rs m m' rs' (by first | exact hstore | (rw [Old.parent_sp_eq]; exact hstore) | (rw [Old.parent_sp_eq] at hstore; exact hstore)) (by first | exact hrs | (rw [Old.parent_sp_eq]; exact hrs) | (rw [Old.parent_sp_eq] at hrs; exact hrs))
    | exec_Mgetparam s fb f sp ofs ty dst c rs m v rs' hfun hlink hload hrs =>
        exact .exec_Mgetparam s fb f sp ofs ty dst c rs m v rs' (by first | exact hfun | (rw [Old.parent_sp_eq]; exact hfun) | (rw [Old.parent_sp_eq] at hfun; exact hfun)) (by first | exact hlink | (rw [Old.parent_sp_eq]; exact hlink) | (rw [Old.parent_sp_eq] at hlink; exact hlink)) (by first | exact hload | (rw [Old.parent_sp_eq]; exact hload) | (rw [Old.parent_sp_eq] at hload; exact hload)) (by first | exact hrs | (rw [Old.parent_sp_eq]; exact hrs) | (rw [Old.parent_sp_eq] at hrs; exact hrs))
    | exec_Mop s f sp op args res c rs m v rs' heval hrs =>
        exact .exec_Mop s f sp op args res c rs m v rs' (by first | exact heval | (rw [Old.parent_sp_eq]; exact heval) | (rw [Old.parent_sp_eq] at heval; exact heval)) (by first | exact hrs | (rw [Old.parent_sp_eq]; exact hrs) | (rw [Old.parent_sp_eq] at hrs; exact hrs))
    | exec_Mload s f sp chunk addr args dst c rs m a v rs' haddr hload hrs =>
        exact .exec_Mload s f sp chunk addr args dst c rs m a v rs' (by first | exact haddr | (rw [Old.parent_sp_eq]; exact haddr) | (rw [Old.parent_sp_eq] at haddr; exact haddr)) (by first | exact hload | (rw [Old.parent_sp_eq]; exact hload) | (rw [Old.parent_sp_eq] at hload; exact hload)) (by first | exact hrs | (rw [Old.parent_sp_eq]; exact hrs) | (rw [Old.parent_sp_eq] at hrs; exact hrs))
    | exec_Mstore s f sp chunk addr args src c rs m m' a rs' haddr hstore hrs =>
        exact .exec_Mstore s f sp chunk addr args src c rs m m' a rs' (by first | exact haddr | (rw [Old.parent_sp_eq]; exact haddr) | (rw [Old.parent_sp_eq] at haddr; exact haddr)) (by first | exact hstore | (rw [Old.parent_sp_eq]; exact hstore) | (rw [Old.parent_sp_eq] at hstore; exact hstore)) (by first | exact hrs | (rw [Old.parent_sp_eq]; exact hrs) | (rw [Old.parent_sp_eq] at hrs; exact hrs))
    | exec_Mcall s fb sp sig ros c rs m f f' ra hfind hfun hra =>
        exact .exec_Mcall s fb sp sig ros c rs m f f' ra (by first | exact hfind | (rw [Old.parent_sp_eq]; exact hfind) | (rw [Old.parent_sp_eq] at hfind; exact hfind)) (by first | exact hfun | (rw [Old.parent_sp_eq]; exact hfun) | (rw [Old.parent_sp_eq] at hfun; exact hfun)) (by first | exact hra | (rw [Old.parent_sp_eq]; exact hra) | (rw [Old.parent_sp_eq] at hra; exact hra)) (fun h => (h : False).elim)
    | exec_Mtailcall s fb stackBlock stackOfs sig ros c rs m f f' m' hfind hfun hlink hretaddr hfree =>
        exact .exec_Mtailcall s fb stackBlock stackOfs sig ros c rs m f f' m' (by first | exact hfind | (rw [Old.parent_sp_eq]; exact hfind) | (rw [Old.parent_sp_eq] at hfind; exact hfind)) (by first | exact hfun | (rw [Old.parent_sp_eq]; exact hfun) | (rw [Old.parent_sp_eq] at hfun; exact hfun)) (by first | exact hlink | (rw [Old.parent_sp_eq]; exact hlink) | (rw [Old.parent_sp_eq] at hlink; exact hlink)) (by first | exact hretaddr | (rw [Old.parent_sp_eq]; exact hretaddr) | (rw [Old.parent_sp_eq] at hretaddr; exact hretaddr)) (fun h => (h : False).elim) (by first | exact hfree | (rw [Old.parent_sp_eq]; exact hfree) | (rw [Old.parent_sp_eq] at hfree; exact hfree)) (fun h => (h : False).elim)
    | exec_Mbuiltin s f sp rs m ef args res c vargs t vres rs' m' hargs hext hrs =>
        exact .exec_Mbuiltin s f sp rs m ef args res c vargs t vres rs' m' (by first | exact hargs | (rw [Old.parent_sp_eq]; exact hargs) | (rw [Old.parent_sp_eq] at hargs; exact hargs)) (by first | exact hext | (rw [Old.parent_sp_eq]; exact hext) | (rw [Old.parent_sp_eq] at hext; exact hext)) (by first | exact hrs | (rw [Old.parent_sp_eq]; exact hrs) | (rw [Old.parent_sp_eq] at hrs; exact hrs))
    | exec_Mgoto s fb f sp lbl c rs m c' hfun hfind =>
        exact .exec_Mgoto s fb f sp lbl c rs m c' (by first | exact hfun | (rw [Old.parent_sp_eq]; exact hfun) | (rw [Old.parent_sp_eq] at hfun; exact hfun)) (by first | exact hfind | (rw [Old.parent_sp_eq]; exact hfind) | (rw [Old.parent_sp_eq] at hfind; exact hfind))
    | exec_Mcond_true s fb f sp cond args lbl c rs m c' rs' heval hfun hfind hrs =>
        exact .exec_Mcond_true s fb f sp cond args lbl c rs m c' rs' (by first | exact heval | (rw [Old.parent_sp_eq]; exact heval) | (rw [Old.parent_sp_eq] at heval; exact heval)) (by first | exact hfun | (rw [Old.parent_sp_eq]; exact hfun) | (rw [Old.parent_sp_eq] at hfun; exact hfun)) (by first | exact hfind | (rw [Old.parent_sp_eq]; exact hfind) | (rw [Old.parent_sp_eq] at hfind; exact hfind)) (by first | exact hrs | (rw [Old.parent_sp_eq]; exact hrs) | (rw [Old.parent_sp_eq] at hrs; exact hrs))
    | exec_Mcond_false s f sp cond args lbl c rs m rs' heval hrs =>
        exact .exec_Mcond_false s f sp cond args lbl c rs m rs' (by first | exact heval | (rw [Old.parent_sp_eq]; exact heval) | (rw [Old.parent_sp_eq] at heval; exact heval)) (by first | exact hrs | (rw [Old.parent_sp_eq]; exact hrs) | (rw [Old.parent_sp_eq] at hrs; exact hrs))
    | exec_Mjumptable s fb f sp arg table c rs m n lbl c' rs' harg hnth hfun hfind hrs =>
        exact .exec_Mjumptable s fb f sp arg table c rs m n lbl c' rs' (by first | exact harg | (rw [Old.parent_sp_eq]; exact harg) | (rw [Old.parent_sp_eq] at harg; exact harg)) (by first | exact hnth | (rw [Old.parent_sp_eq]; exact hnth) | (rw [Old.parent_sp_eq] at hnth; exact hnth)) (by first | exact hfun | (rw [Old.parent_sp_eq]; exact hfun) | (rw [Old.parent_sp_eq] at hfun; exact hfun)) (by first | exact hfind | (rw [Old.parent_sp_eq]; exact hfind) | (rw [Old.parent_sp_eq] at hfind; exact hfind)) (by first | exact hrs | (rw [Old.parent_sp_eq]; exact hrs) | (rw [Old.parent_sp_eq] at hrs; exact hrs))
    | exec_Mreturn s fb stackBlock stackOfs c rs m f m' hfun hlink hretaddr hfree =>
        exact .exec_Mreturn s fb stackBlock stackOfs c rs m f m' (by first | exact hfun | (rw [Old.parent_sp_eq]; exact hfun) | (rw [Old.parent_sp_eq] at hfun; exact hfun)) (by first | exact hlink | (rw [Old.parent_sp_eq]; exact hlink) | (rw [Old.parent_sp_eq] at hlink; exact hlink)) (by first | exact hretaddr | (rw [Old.parent_sp_eq]; exact hretaddr) | (rw [Old.parent_sp_eq] at hretaddr; exact hretaddr)) (fun h => (h : False).elim) (by first | exact hfree | (rw [Old.parent_sp_eq]; exact hfree) | (rw [Old.parent_sp_eq] at hfree; exact hfree))
    | exec_function_internal s fb rs m f m₁ m₂ m₃ stackBlock rs' hfun halloc hlink hretaddr hrs =>
        exact .exec_function_internal s fb rs m f m₁ m₂ m₃ stackBlock rs' (by first | exact hfun | (rw [Old.parent_sp_eq]; exact hfun) | (rw [Old.parent_sp_eq] at hfun; exact hfun)) (by first | exact halloc | (rw [Old.parent_sp_eq]; exact halloc) | (rw [Old.parent_sp_eq] at halloc; exact halloc)) (by first | exact hlink | (rw [Old.parent_sp_eq]; exact hlink) | (rw [Old.parent_sp_eq] at hlink; exact hlink)) (by first | exact hretaddr | (rw [Old.parent_sp_eq]; exact hretaddr) | (rw [Old.parent_sp_eq] at hretaddr; exact hretaddr)) (by first | exact hrs | (rw [Old.parent_sp_eq]; exact hrs) | (rw [Old.parent_sp_eq] at hrs; exact hrs))
    | exec_function_external s fb rs m t rs' ef args result m' hfun hargs hext hrs =>
        exact .exec_function_external s fb rs m t rs' ef args result m' (by first | exact hfun | (rw [Old.parent_sp_eq]; exact hfun) | (rw [Old.parent_sp_eq] at hfun; exact hfun)) (by first | exact hargs | (rw [Old.parent_sp_eq]; exact hargs) | (rw [Old.parent_sp_eq] at hargs; exact hargs)) (by first | exact hext | (rw [Old.parent_sp_eq]; exact hext) | (rw [Old.parent_sp_eq] at hext; exact hext)) (fun h => (h : False).elim) (fun h => (h : False).elim) (by first | exact hrs | (rw [Old.parent_sp_eq]; exact hrs) | (rw [Old.parent_sp_eq] at hrs; exact hrs))
    | exec_return s f sp ra c rs m =>
        exact .exec_return s f sp ra c rs m 

/-- At the default instance, the Mach semantics of a program is the semantics
    before round 3. -/
theorem Old.semantics_eq [ExternalCalls] (rao : Function → code → Ptrofs → Prop) (p : program) :
    @Mach.semantics _ Origin.null rao p = Old.semantics rao p := by
  have : @Mach.Step _ Origin.null rao = Old.Step rao := by
    funext ge s t s'
    exact propext (Old.step_iff rao ge s t s')
  unfold Mach.semantics Old.semantics
  rw [this]

/-- The instance that elaboration finds for `Mach.Origin` when no other is in
    scope is the default one. -/
example : (inferInstance : Origin) = Origin.null := rfl

end Mach
end LCC

#print axioms LCC.Mach.Old.step_iff
#print axioms LCC.Mach.Old.semantics_eq

/-! ## What the statements depend on -/

open Lean Elab Command in
/-- The constants that the type of each given theorem depends on: constants in
    types, in the values of definitions, and in the constructors and recursors of
    inductive types. Proofs (values of theorems) are not followed. -/
def statementClosure (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[]
  for r in roots do
    if let some info := env.find? r then
      for c in info.type.getUsedConstants do
        todo := todo.push c
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some info := env.find? c | continue
    let mut next := info.type.getUsedConstants
    match info with
    | .defnInfo d => next := next ++ d.value.getUsedConstants
    | .opaqueInfo d => next := next ++ d.value.getUsedConstants
    | .inductInfo d => next := next ++ d.ctors.toArray ++ d.all.toArray
    | .ctorInfo d => next := next.push d.induct
    | .recInfo d => next := next ++ d.all.toArray
    | _ => pure ()
    for n in next do
      if !seen.contains n then todo := todo.push n
  return seen

open Lean Elab Command in
/-- `#statement_closure thm* avoiding (mod+) changed (decl*)`: prints, for the
    statements of the theorems, how many constants they depend on and which of
    them come from the given modules. Fails if one of the `changed` declarations
    is among them, or if a `changed` name does not exist. -/
elab "#statement_closure " thms:ident* " modules " mods:ident* " changed " decls:ident* : command => do
  let env ← getEnv
  let roots ← thms.mapM fun t => liftCoreM <| realizeGlobalConstNoOverload t
  let closure := statementClosure env roots
  let mods := mods.map (·.getId)
  let mut fromMods : Array (Name × Name) := #[]
  for c in closure.toList do
    if let some idx := env.getModuleIdxFor? c then
      let m := env.header.moduleNames[idx.toNat]!
      if mods.contains m then fromMods := fromMods.push (m, c)
  let shown := fromMods.qsort (fun a b => a.1.toString ++ a.2.toString < b.1.toString ++ b.2.toString)
  logInfo m!"{closure.size} constants in the statements of {roots}"
  for m in mods do
    let cs := (shown.filter (·.1 == m)).map (·.2)
    let own := cs.filter fun c => !c.isInternal && !(c.components.any fun p =>
      ["rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "below", "brecOn", "sizeOf_spec", "injEq", "inj",
        "ctorIdx", "ctorElim", "ctorElimType", "toCtorIdx", "ofNat", "binductionOn", "ibelow"].contains p.toString)
    logInfo m!"from {m}: {cs.size} constants; named: {own.qsort (·.toString < ·.toString)}"
  let mut bad : Array Name := #[]
  for d in decls do
    let n ← liftCoreM <| realizeGlobalConstNoOverload d
    if closure.contains n then bad := bad.push n
    -- also everything generated under a changed declaration
    for c in closure.toList do
      if n.isPrefixOf c && c != n then bad := bad.push c
  unless bad.isEmpty do
    throwError "the statements depend on changed declarations: {bad}"
  logInfo m!"none of the {decls.size} changed declarations is in the statements"

#statement_closure
  LCC.Compiler.transf_c_program_correct
  LCC.Compiler.separate_transf_c_program_correct
  LCC.Complements.transf_c_program_preservation
  LCC.Complements.transf_c_program_is_refinement
  LCC.CompilerTrace.transf_c_program_outcome
  modules LCC.Backend.Mach LCC.Backend.Stackingproof LCC.X86.Asmgenproof1 LCC.X86.Stacklayout
  changed
  LCC.Mach.Origin LCC.Mach.Origin.null LCC.Mach.Origin.null_sp LCC.Mach.parent_sp
  LCC.Mach.return_slot LCC.Mach.slot_intact LCC.Mach.args_below LCC.Mach.has_signature
  LCC.Mach.Step LCC.Mach.semantics LCC.Mach.wf_step
  LCC.Stacklayout.outgoing_below
