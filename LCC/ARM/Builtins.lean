/- Built-in functions with a known meaning (common/Builtins0.v), on 32-bit
   ARM values. arm/Builtins1.v adds nothing. The byte-order builtins are
   compositions of encoding and decoding, so the byte order chosen in
   Memdata does not matter. -/
import LCC.ARM.Upper.Inject
import LCC.ARM.Upper.Builtins0

namespace LCC.ARM.Builtins

def function (cfg : Config) (b : standard_builtin) (args : List Val) : Option Val :=
  letI : Upper.Conf := ⟨cfg⟩
  (Upper.standard_builtin_sem b).bs_sem args

def known (name : String) (sg : Signature) : Option standard_builtin :=
  lookup_builtin standard_builtin_sig name sg standard_builtin_table

theorem known_sig {name : String} {sg : Signature} {b : standard_builtin} (h : known name sg = some b) :
    standard_builtin_sig b = sg := lookup_builtin_sig standard_builtin_sig _ _ _ _ h

variable {cfg : Config} {b : standard_builtin} {args args' : List Val} {v : Val}

/-- Results have the type of the signature. -/
theorem function_type (h : function cfg b args = some v) :
    v.has_type (proj_sig_res (standard_builtin_sig b)) := by
  letI : Upper.Conf := ⟨cfg⟩
  have ty := (Upper.standard_builtin_sem b).bs_well_typed args
  rw [show (Upper.standard_builtin_sem b).bs_sem args = some v from h] at ty
  exact Upper.Val.has_proj_xtype v _ ty

theorem function_inject {j : Meminj} (h : function cfg b args = some v) (r : ListForall2 (Val.inject j) args args') :
    ∃ v', function cfg b args' = some v' ∧ Val.inject j v v' := by
  letI : Upper.Conf := ⟨cfg⟩
  have i := (Upper.standard_builtin_sem b).bs_inject j args args' (Upper.OpInject.ups r)
  rw [show (Upper.standard_builtin_sem b).bs_sem args = some v from h] at i
  cases e : (Upper.standard_builtin_sem b).bs_sem args' with
  | none => rw [e] at i; exact i.elim
  | some v' => rw [e] at i; exact ⟨v',e,Upper.OpInject.down i⟩

theorem function_lessdef (h : function cfg b args = some v) (r : ListForall2 Asmgen.Lessdef args args') :
    ∃ v', function cfg b args' = some v' ∧ Asmgen.Lessdef v v' := by
  letI : Upper.Conf := ⟨cfg⟩
  obtain ⟨v',h',i⟩ := function_inject h
    (Upper.OpInject.downs ((Upper.val_inject_list_lessdef _ _).mp (Upper.OpInject.less_ups r)))
  exact ⟨v',h',Upper.OpInject.less_down ((Upper.val_inject_lessdef _ _).mpr (Upper.OpInject.up i))⟩

end LCC.ARM.Builtins
