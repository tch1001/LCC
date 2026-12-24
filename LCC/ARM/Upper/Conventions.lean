/- Machine registers, locations and calling conventions for the passes above
   LTL: those of the backend, for the configuration of the instance argument,
   under the names of `LCC/X86/Machregs.lean`, `LCC/Backend/Locations.lean`
   and `LCC/Backend/Conventions.lean`. -/
import LCC.ARM.Lineartyping
import LCC.ARM.Upper.Op

namespace LCC.ARM.Upper

abbrev mreg := Mreg
abbrev slot := Slot
abbrev loc := Loc

variable [Conf]

abbrev destroyed_by_op (op : Operation) : List mreg := ARM.destroyed_by_op Conf.cfg op

abbrev mregs_for_operation (op : Operation) : List (Option mreg) × Option mreg :=
  ARM.mregs_for_operation Conf.cfg op

/-- `Conventions1.allocatable_registers`. -/
abbrev allocatable_registers (_ : Unit) : AllocRegs := ARM.allocatable_registers Conf.cfg

abbrev loc_result (sg : Signature) : Rpair mreg := ARM.loc_result Conf.cfg sg

theorem loc_result_type (sig : Signature) :
    subtype (proj_sig_res sig) (typ_rpair mreg_type (loc_result sig)) = true :=
  ARM.loc_result_type Conf.cfg sig

theorem loc_result_caller_save (s : Signature) :
    forall_rpair (fun r => is_callee_save r = false) (loc_result s) :=
  ARM.loc_result_caller_save Conf.cfg s

theorem loc_result_pair (sg : Signature) :
    match loc_result sg with
    | .One _ => True
    | .Twolong r₁ r₂ =>
        r₁ ≠ r₂ ∧ proj_sig_res sg = .Tlong ∧ subtype .Tint (mreg_type r₁) = true ∧
        subtype .Tint (mreg_type r₂) = true ∧ Archi.ptr64 = false := by
  have h := ARM.loc_result_pair Conf.cfg sg
  unfold loc_result
  cases e : ARM.loc_result Conf.cfg sg with
  | One _ => trivial
  | Twolong r₁ r₂ =>
    rw [e] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, rfl⟩

theorem loc_result_exten (s₁ s₂ : Signature) (h : s₁.sig_res = s₂.sig_res) :
    loc_result s₁ = loc_result s₂ := ARM.loc_result_exten Conf.cfg s₁ s₂ h

abbrev loc_arguments (s : Signature) : List (Rpair loc) := ARM.loc_arguments Conf.cfg s

theorem loc_arguments_acceptable (s : Signature) (p : Rpair loc) (h : p ∈ loc_arguments s) :
    forall_rpair loc_argument_acceptable p := ARM.loc_arguments_acceptable Conf.cfg s p h

theorem loc_arguments_main : loc_arguments signature_main = [] :=
  ARM.loc_arguments_main Conf.cfg

theorem loc_arguments_acceptable_2 (s : Signature) (l : loc)
    (h : l ∈ regs_of_rpairs (loc_arguments s)) : loc_argument_acceptable l :=
  ARM.loc_arguments_acceptable_2 Conf.cfg s l h

abbrev size_arguments (s : Signature) : Int := ARM.size_arguments Conf.cfg s

theorem size_arguments_above (s : Signature) : size_arguments s ≥ 0 :=
  ARM.size_arguments_above Conf.cfg s

theorem loc_arguments_bounded (s : Signature) (ofs : Int) (ty : Typ)
    (h : .S .Outgoing ofs ty ∈ regs_of_rpairs (loc_arguments s)) :
    ofs + slot_typesize ty ≤ size_arguments s :=
  ARM.loc_arguments_bounded Conf.cfg s ofs ty h

abbrev loc_parameters (s : Signature) : List (Rpair loc) := ARM.loc_parameters Conf.cfg s

theorem incoming_slot_in_parameters (ofs : Int) (ty : Typ) (sg : Signature)
    (h : .S .Incoming ofs ty ∈ regs_of_rpairs (loc_parameters sg)) :
    .S .Outgoing ofs ty ∈ regs_of_rpairs (loc_arguments sg) :=
  ARM.incoming_slot_in_parameters Conf.cfg ofs ty sg h

abbrev tailcall_possible (s : Signature) : Prop := ARM.tailcall_possible Conf.cfg s

abbrev tailcall_is_possible (sg : Signature) : Bool := ARM.tailcall_is_possible Conf.cfg sg

theorem tailcall_is_possible_correct (s : Signature) (h : tailcall_is_possible s = true) :
    tailcall_possible s := ARM.tailcall_is_possible_correct Conf.cfg s h

theorem zero_size_arguments_tailcall_possible (sg : Signature) (hsize : size_arguments sg = 0) :
    tailcall_possible sg := ARM.zero_size_arguments_tailcall_possible Conf.cfg sg hsize

theorem locmap_get_set_loc_result (sg : Signature) (v : Val) (rs : Locmap.t) (l : loc)
    (h : match l with
      | .R r => is_callee_save r = true
      | .S _ _ _ => True) :
    Locmap.setpair (loc_result sg) v rs l = rs l :=
  setpair_result_other Conf.cfg sg v rs l h

theorem locmap_get_set_loc_result_callee_save (sg : Signature) (v : Val) (rs : Locmap.t)
    (l : loc) (h : callee_save_loc l) : Locmap.setpair (loc_result sg) v rs l = rs l := by
  apply locmap_get_set_loc_result
  cases l with
  | R r => exact h
  | S _ _ _ => trivial

end LCC.ARM.Upper
