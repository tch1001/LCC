"""Parameters of tools/specialise.py for the passes above LTL on 32-bit ARM.

AArch64 shares LCC.Common with x86-64, because its pointers have 64 bits. ARM
cannot: the copies here start with LCC/Common/AST.lean. They live in
LCC.ARM.Upper, so a name resolves to the copy, then to the ARM backend
(values, operators, registers, programs), then to the parts of LCC that do
not mention the pointer size.
"""

NAME = "ARM.Upper"
DIR = "ARM/Upper"
SCRIPT = "arm_upper"

PRELUDE = """
variable [Conf]
set_option linter.unusedSectionVars false
"""

COMMON = "AST Values Memdata Memory Linking Globalenvs Builtins0 Builtins Events Smallstep Behaviors Determinism".split()
IMPORTS = {f"LCC.Common.{m}": f"import LCC.ARM.Upper.{m}" for m in COMMON}
IMPORTS["LCC.X86.Builtins1"] = "import LCC.ARM.Upper.Builtins1"
IMPORTS["LCC.X86.Op"] = "import LCC.ARM.Upper.Op"
for m in ("LCC.X86.Machregs", "LCC.X86.Conventions1", "LCC.Backend.Conventions"):
    IMPORTS[m] = "import LCC.ARM.Upper.Conventions"
IMPORTS["LCC.Backend.Locations"] = "import LCC.ARM.Upper.LocationsOrder"
IMPORTS |= {f"LCC.Backend.{m}": f"import LCC.ARM.Upper.{m}"
            for m in """Registers RTL RTLtyping Liveness LTL Allocation XTL Splitting IRC
                Regalloc Renumber Tailcall Inlining Inliningspec Unusedglob Cminor CminorSel
                Cminortyping RTLgen RTLgenspec Selection Selectionaux""".split()}
IMPORTS |= {f"LCC.X86.{m}": f"import LCC.ARM.Upper.{m}"
            for m in """SelectOp SelectOpproof SplitLong SplitLongproof SelectLong SelectLongproof
                SelectDiv SelectDivproof""".split()}

REGEXES = []

# Operations on values with the same definition in the ARM backend.
VAL = """has_type has_type_list neg negf absf negfs absfs maketotal intoffloat intuoffloat
    floatofint floatofintu intofsingle intuofsingle singleofint singleofintu notint of_bool is_bool
    norm_bool boolval notbool zero_ext sign_ext add sub mul mulhs mulhu divs mods divu modu
    add_carry sub_overflow negative and or xor shl shr shr_carry shrx shru rol rolm ror
    longofwords loword hiword weak_valid_ptr cmp_bool cmp_different_blocks cmpu_bool cmpf_bool
    cmpfs_bool of_optbool cmp cmpu cmpf cmpfs offset_ptr normalize select load_result""".split()

# The NaN results of the target.
FLOATS = [(f"({ty}.{op} f1 f2)", f"(Target.{fp}.{op} Conf.cfg.target f1 f2)")
          for ty, fp in (("Float", "fp64"), ("Float32'", "fp32")) for op in ("add", "sub", "mul", "div")]
FLOATS += [("(Float.to_single f)", "(Conf.cfg.target.to_single f)"),
           ("(Float.of_single f)", "(Conf.cfg.target.of_single f)")]

# On x86-64 the pointer cases belong to the 64-bit operations; here they
# belong to the 32-bit ones. So these theorems exchange their proofs.
WIDTHS = {
    "names": [("I64", "I32"), ("Int64", "Int32"), ("Vlong", "Vint"), ("inject_long", "inject_int"),
              ("of_int64", "of_int"), ("to_int64", "to_int"), ("of_int64_eq", "of_int_eq"),
              ("to_int64_eq", "to_int_eq")],
    "unqualified": [("addl", "add"), ("subl", "sub"), ("negl", "neg"), ("cmplu_bool", "cmpu_bool"),
                    ("cmplu", "cmpu")],
    "then": [(r"\n *simp only \[POfs\.of_int_eq\]", "")],
}

# Where a module uses I64 only for pointer offsets.
OFFSETS = [(r"\bI64\.", "I32.")]

# The addressing of symbols does not depend on their relocation.
ORACLE = [(r"omit \[SelectOp\.SymbolRelocationOracle\] in\n", ""),
          (r"\[SelectOp\.SymbolRelocationOracle\]\s*", "")]

# As in the backend, a block copy does not cross the end of the address space.
MEMCPY = [
    ("      (hsrcAl : 0 < sz → al ∣ POfs.unsigned osrc)\n"
     "      (hdstAl : 0 < sz → al ∣ POfs.unsigned odst)\n",
     "      (hsrcAl : 0 < sz → al ∣ POfs.unsigned osrc ∧ POfs.unsigned osrc + sz ≤ I32.modulus)\n"
     "      (hdstAl : 0 < sz → al ∣ POfs.unsigned odst ∧ POfs.unsigned odst + sz ≤ I32.modulus)\n"),
    ("/-- `Events.extcall_memcpy_ok` memory-injection obligation. -/\n",
     """private theorem area_top {f : Meminj} {m m' : Mem} (hinj : Mem.inject f m m') {b b' : Block} {delta sz : Int}
    {ofs : Ptrofs} (hf : f b = some (b', delta)) (hpos : 0 < sz)
    (hr : Mem.range_perm m b (POfs.unsigned ofs) (POfs.unsigned ofs + sz) .Cur .Nonempty)
    (top : POfs.unsigned ofs + sz ≤ I32.modulus) :
    POfs.unsigned ofs + delta + sz ≤ I32.modulus := by
  have r : 0 ≤ POfs.unsigned ofs ∧ POfs.unsigned ofs ≤ I32.max_unsigned := I32.unsigned_range_2 ofs
  have hm : I32.modulus = I32.max_unsigned + 1 := by decide
  have e : POfs.unsigned (POfs.repr (POfs.unsigned ofs + sz - 1)) = POfs.unsigned ofs + sz - 1 :=
    I32.unsigned_repr _ (by omega) (by omega)
  have a := Mem.address_inject hinj (ofs := POfs.repr (POfs.unsigned ofs + sz - 1))
    (by rw [e]; exact hr _ (by omega)) hf
  have u := I32.unsigned_range_2 (POfs.add (POfs.repr (POfs.unsigned ofs + sz - 1)) (POfs.repr delta))
  rw [show I32.unsigned (POfs.add (POfs.repr (POfs.unsigned ofs + sz - 1)) (POfs.repr delta)) = _ from a, e] at u
  omega

/-- `Events.extcall_memcpy_ok` memory-injection obligation. -/
"""),
    ("(hsrcAl hpos) hfsrc", "(hsrcAl hpos).1 hfsrc"),
    ("(hdstAl hpos) hfdst", "(hdstAl hpos).1 hfdst"),
    ("(fun _ => hsrcAl') (fun _ => hdstAl') hsep' hl' hs'",
     "(fun _ => ⟨hsrcAl', by rw [hsrcAddr]; exact area_top hinj hfsrc hpos hrSrc (hsrcAl hpos).2⟩)\n"
     "                    (fun _ => ⟨hdstAl', by rw [hdstAddr]; exact area_top hinj hfdst hpos hrDst (hdstAl hpos).2⟩)\n"
     "                    hsep' hl' hs'"),
]

MODULES = {
    # Types, signatures and external functions are shared; initialisation
    # data, programs and builtin arguments are those of LCC.ARM.
    "AST": {
        "source": "LCC/Common/AST.lean",
        "imports": ["LCC.ARM.Upper.Base", "LCC.ARM.Mach"],
        "from": "/-! ## Initialization data for global variables -/",
        "drop": """InitData init_data_size Globvar Globdef Program BuiltinArg BuiltinRes
            map_builtin_arg map_builtin_res BuiltinArgConstraint""".split(),
        "drop_ranges": [("ExternalFunction", "forall_rpair")],
    },
    "Values": {
        "source": "LCC/Common/Values.lean",
        "from": "/-! ## Values -/",
        "imports": ["LCC.ARM.Upper.AST"],
        "swap": {
            **WIDTHS,
            "late": ["cmplu_bool_lessdef"],
            "theorems": [("addl_assoc", "add_assoc"), ("subl_addl_opp", "sub_add_opp"),
                         ("subl_addl_l", "sub_add_l"), ("subl_addl_r", "sub_add_r"),
                         ("negate_cmplu_bool", "negate_cmpu_bool"),
                         ("swap_cmplu_bool", "swap_cmpu_bool"),
                         ("cmplu_bool_lessdef", "cmpu_bool_lessdef"),
                         ("addl_inject", "add_inject"), ("subl_inject", "sub_inject"),
                         ("cmplu_bool_inject", "cmpu_bool_inject")],
        },
        "drop": ["Val", "Vzero", "Vone", "Vmone", "Vtrue", "Vfalse", "Vnullptr", "Vptrofs", *VAL],
        "edits": [
            ("instance : Inhabited Val := ⟨Vundef⟩\n", ""),
            ("\nnamespace Val\n", f"\nnamespace Val\n\nexport LCC.ARM.Val ({' '.join(VAL)})\n"),
            *FLOATS,
            ("has_type (Vptr b ofs) Tptr :=\n  rfl", "has_type (Vptr b ofs) Tptr :=\n  trivial"),
            ("inj_type t) := by\n  cases v <;> cases t <;> simp_all [has_type, has_rettype, inj_type]",
             "inj_type t) := by\n"
             "  cases v <;> cases t <;> simp_all [has_type, has_rettype, inj_type, Archi.ptr64]"),
            ("inject mi (Vptrofs i) (Vptrofs i) := .inject_long _",
             "inject mi (Vptrofs i) (Vptrofs i) := .inject_int _"),
        ],
    },
    # Bytes and permissions do not depend on the target. The memory of the
    # backend, LCC.Mem, has the same ones, which makes it easy to relate.
    "Memdata": {
        "source": "LCC/Common/Memdata.lean",
        "imports": ["LCC.Common.Memdata"],
        "drop": "size_chunk size_chunk_nat Quantity size_quantity_nat bytes_of_int int_of_bytes".split(),
        "patch": "tools/arm_upper/Memdata.lean",
    },
    "Memory": {
        "source": "LCC/Common/Memory.lean",
        "imports": ["LCC.Common.Memory"],
        "drop": "Permission perm_order perm_order_trans perm_order_dec PermKind".split(),
        "patch": "tools/arm_upper/Memory.lean",
        "regexes": OFFSETS,
    },
    "Linking": {
        "source": "LCC/Common/Linking.lean",
        "imports": ["LCC.Common.Linking"],
        "drop": "NList NList.first NList.last NIn NListForall2 NListForall2.imply".split(),
    },
    "Globalenvs": {
        "source": "LCC/Common/Globalenvs.lean",
        "patch": "tools/arm_upper/Globalenvs.lean",
    },
    # The names and signatures of the builtins are shared.
    "Builtins0": {
        "source": "LCC/Common/Builtins0.lean",
        "imports": ["LCC.Common.Builtins0"],
        "drop": """lookup_builtin lookup_builtin_sig standard_builtin standard_builtin_table
            standard_builtin_sig I32.zero_ext_16_repr_of_lt""".split(),
        "edits": [
            ("Xfloat Float.sqrt", "Xfloat (Target.fp64.sqrt Conf.cfg.target)"),
            ("""
        case Vptr.Vptr b1 o1 b2 o2 =>
          show Val.has_rettype
            (if b1 = b2 then Vlong (POfs.to_int64 (POfs.sub o1 o2))
             else Vundef) Xlong
          split <;> trivial)""", ")"),
        ],
    },
    "Builtins": {"source": "LCC/Common/Builtins.lean"},
    "Events": {
        "source": "LCC/Common/Events.lean",
        "imports": ["LCC.ARM.Event"],
        "drop": ["Eventval", "Event", "Trace"],
        "regexes": OFFSETS,
        "edits": [
            ("        unfold Vptrofs\n        split <;> constructor\n", "        exact .inject_int _\n"),
            ("          | inject_long _ =>\n            have hr :=", "          | inject_int _ =>\n            have hr :="),
            ("        · simpa [Vnullptr, Archi.ptr64] using\n            (Extcall",
             "        · simpa [Vnullptr, Vzero] using\n            (Extcall"),
            *MEMCPY,
        ],
    },
    "Smallstep": {"source": "LCC/Common/Smallstep.lean"},
    "Behaviors": {"source": "LCC/Common/Behaviors.lean"},
    "Determinism": {"source": "LCC/Common/Determinism.lean"},
    "VerifiedPass": {
        "source": "LCC/Target/VerifiedPass.lean",
        "namespace": "LCC.Target",
        "as": "Pass",
        "edits": [("LCC.behavior_improves", "behavior_improves")],
    },
    # Register maps are shared; the lemmas on values are not.
    "Registers": {
        "imports": ["LCC.Backend.Registers", "LCC.ARM.Upper.Values"],
        "keep": """regmap_setres regs_lessdef regs_lessdef_regs set_reg_lessdef
            set_res_lessdef""".split(),
    },
    "RTL": {},
    "RTLtyping": {"edits": [("rw [tailcall_is_possible, List", "rw [tailcall_is_possible, ARM.tailcall_is_possible, List")]},
    "Liveness": {},
    "LocationsOrder": {
        "source": "LCC/Backend/Locations.lean",
        "imports": ["LCC.ARM.Upper.Conventions", "LCC.Lib.Ordered"],
        "from": "/-! ## Total ordering over locations -/",
    },
    # The syntax of LTL and the functions on location sets are those of the
    # backend; the semantics has the memories and environments of this copy.
    "LTL": {
        "drop": """node Instruction bblock code Function fundef program funsig locset call_regs
            return_regs undef_caller_save_regs Stackframe reglist undef_regs destroyed_by_getstack
            parent_locset successors_block""".split(),
        "edits": [
            ("import LCC.ARM.Upper.Conventions\n",
             "import LCC.ARM.LTL\nimport LCC.ARM.Upper.LocationsOrder\n"),
            ("\nnamespace LTL\n", """
namespace LTL

open LCC.ARM.LTL

abbrev node := LCC.ARM.LTL.Node
abbrev bblock := LCC.ARM.LTL.Block
abbrev code := LCC.ARM.LTL.Code
abbrev fundef := LCC.ARM.LTL.Fundef
abbrev program := LCC.ARM.LTL.Program
"""),
        ],
    },
    "Allocation": {},
    "Allocproof": {
        "regexes": [*OFFSETS, (r"\[loc_argument_acceptable\]", "[loc_argument_acceptable, loc_argument_charact]")],
        "edits": [
            ("  case Vptr => simp [hptr] at hty\n", ""),
            ("unfold loc_parameters\n", "unfold loc_parameters ARM.loc_parameters\n"),
            ("[type_of_addressing, type_of_addressing_gen]", "[type_of_addressing]"),
            ("simp [Val.longofwords, Val.hiword, I32.hi_ofwords]", "simp [Val.longofwords, Val.hiword, I64.hi_ofwords]"),
            ("simp [Val.longofwords, Val.loword, I32.lo_ofwords]", "simp [Val.longofwords, Val.loword, I64.lo_ofwords]"),
        ],
    },
    "XTL": {"edits": [("LCC.is_stack_reg r", "ARM.is_stack_reg r")]},
    "Splitting": {},
    "IRC": {
        "cut": [("/-- Runtime representation of a `Machregs.mreg`",
                 "/-- Runtime representation of an `AST.typ`"),
                ("/-! ## Deterministic parity guards -/", "end IRC\n")],
        "edits": [("/-- Runtime representation of an `AST.typ`. -/",
                   "/-- Constant constructors, numbered in the order of `arm/Machregs.v`. -/\n"
                   "def ovOfMreg (r : mreg) : OCamlValue := .imm (all_mregs.idxOf r)\n\n"
                   "/-- Runtime representation of an `AST.typ`. -/")],
    },
    "Regalloc": {
        "cut": [("-- An integer-register cycle is broken", "/-- `Regalloc.transl_instr`. -/"),
                ("/-! ## Optional allocation trace", "/-- The instance the verified validator"),
                ("/-! ## Tests", "end Regalloc\n")],
        "edits": [("import LCC.Backend.PrintXTL\nimport LCC.Backend.PrintLTL\n", ""),
                  ("namespace Regalloc\n",
                   "namespace Regalloc\n\nderiving instance Inhabited for Loc\n")],
    },
    "Renumber": {},
    "Renumberproof": {},
    "Tailcall": {},
    "Tailcallproof": {"drop_ranges": [("eval_condition_extends", "eval_operation_lessdef")]},
    # A [csimp] theorem admits no further argument.
    "Inlining": {"prelude": "\n"},
    "Inliningaux": {},
    "Inliningspec": {},
    "Inliningproof": {},
    "Unusedglob": {},
    # The lemmas on the evaluation of x86-64 operators are not used.
    "Unusedglobproof": {
        "cut": [("/-! ### Injection compatibility of x86 evaluations", "end Soundness\n")],
        "regexes": OFFSETS,
    },
    "Switch": {
        "source": "LCC/Common/Switch.lean",
        "imports": ["LCC.Common.Switch", "LCC.ARM.Upper.Values"],
        "keep": ["switch_argument"],
    },
    "Cminor": {"imports": ["LCC.ARM.Upper.Switch"]},
    "Cminortyping": {},
    "CminorSel": {"edits": [("@[simp] private theorem length_lift_exprlist",
                             "omit [Conf] in\n@[simp] private theorem length_lift_exprlist")]},
    "RTLgen": {},
    "RTLgenaux": {},
    "RTLgenspec": {},
    "RTLgenproof": {"regexes": [*OFFSETS, (r"\bLCC\.EvalBuiltinArg\b", "Upper.EvalBuiltinArg")]},
    "SplitLong": {"dir": "LCC/X86", "prelude": "\n"},
    # On x86-64 the statements for 32-bit pointers are vacuous.
    "SplitLongproof": {
        "dir": "LCC/X86",
        "drop_ranges": [("eval_cmplu", "eval_cmplu")],
        "patch": "tools/arm_upper/SplitLongproof.lean",
        "imports": ["LCC.Flocq.FloatConv"],
        "edits": [
            ("(.Vfloat (Float32'.to_double f))", "(.Vfloat (Conf.cfg.target.of_single f))", 6),
            ("(Float.to_long (Float32'.to_double f)).map", "(Float.to_long (Conf.cfg.target.of_single f)).map"),
            ("(Float.to_longu (Float32'.to_double f)).map", "(Float.to_longu (Conf.cfg.target.of_single f)).map"),
            ("rw [float32_to_long_double f n hto]", "rw [of_single_to_long f n hto]"),
            ("rw [float32_to_longu_double f n hto]", "rw [of_single_to_longu f n hto]"),
            ("/-- `SplitLongproof.helper_functions_declared`. -/\n", """/-- The NaN results of the target do not matter for a conversion that is defined. -/
private theorem of_single_to_long (f : Float32') (n : Int64)
    (h : Float32'.to_long f = some n) :
    Float.to_long (Conf.cfg.target.of_single f) = some n := by
  cases f with
  | B754_nan s p hp =>
      simp [Float32'.to_long, BinaryFloat.ZofB_range, BinaryFloat.ZofB] at h
  | _ => exact float32_to_long_double _ n h

private theorem of_single_to_longu (f : Float32') (n : Int64)
    (h : Float32'.to_longu f = some n) :
    Float.to_longu (Conf.cfg.target.of_single f) = some n := by
  cases f with
  | B754_nan s p hp =>
      simp [Float32'.to_longu, BinaryFloat.ZofB_range, BinaryFloat.ZofB] at h
  | _ => exact float32_to_longu_double _ n h

/-- `SplitLongproof.helper_functions_declared`. -/
""")],
    },
    "SelectDiv": {"dir": "LCC/X86", "prelude": "\n"},
    # The arithmetic is that of the shared proof. The 64-bit operators, for which
    # that proof has its own lemmas, are those of SplitLong; they call the helpers.
    "SelectDivproof": {
        "dir": "LCC/X86",
        "drop": """eval_andlimm64 eval_addlimm64 eval_oleal1_inv addl_zero_lessdef eval_shllimm64
            val_mull_shl_one eval_mullimm_base64""".split(),
        "proofs": {
            f"{op}64{sound}": "by\n  obtain ⟨prog, rfl, H⟩ := HelpersDeclared.declared (ge := ge)\n"
                f"  exact SplitLongproof.{op}{sound} prog {args}"
            for ops, sound, args in (
                ("eval_longconst", "", "sp e mem le n"),
                ("is_longconst", "_sound", "sp e mem le a v n hc ha"),
                ("eval_divlu_base eval_divls_base", "", "_ sp e mem H le a b x y z ha hb hdiv"),
                ("eval_modlu_base eval_modls_base", "", "_ sp e mem H le a b x y z ha hb hmod"),
                ("eval_shrluimm eval_shrlimm eval_mullhu eval_mullhs eval_mullimm", "",
                 "_ sp e mem n H le a x ha"),
                ("eval_shrxlimm", "", "_ sp e mem le a n x z H ha hshift"),
                ("eval_andl", "", "sp e mem le a x b y ha hb"),
                ("eval_addl eval_subl", "", "sp e mem rfl le a x b y ha hb"))
            for op in ops.split()
        },
        "regexes": [
            (r"omit \[CompilerOptions\] \[SplitLong\.HelperFunctions\] in\n"
             r"(private theorem eval_(?:andl|addl|subl)64)", r"omit [CompilerOptions] in\n\1"),
            (r"\[SplitLong\.HelperFunctions\] in\n", "[HelpersDeclared ge] [SplitLong.HelperFunctions] in\n")],
        "edits": [
            ("import LCC.ARM.Upper.SplitLongproof\n", "import LCC.ARM.Upper.SelectLongproof\n"),
            ("variable [SplitLong.HelperFunctions]\n\n", ""),
            ("omit [CompilerOptions] in\nprivate theorem eval_longconst64",
             "variable [SplitLong.HelperFunctions] [HelpersDeclared ge]\n\n"
             "omit [CompilerOptions] in\nprivate theorem eval_longconst64"),
            ("section SmartConstructors\n", "section SmartConstructors\n\nopen SelectLongproof (HelpersDeclared)\n"),
            ("    Float.div x y = Float.mul x z",
             "    Target.fp64.div Conf.cfg.target x y = Target.fp64.mul Conf.cfg.target x z"),
            ("    Float32'.div x y = Float32'.mul x z",
             "    Target.fp32.div Conf.cfg.target x y = Target.fp32.mul Conf.cfg.target x z"),
            ("unfold Float.div Float.mul BinaryFloat.Bdiv", "unfold Target.Format.div Target.Format.mul BinaryFloat.Bdiv"),
            ("unfold Float32'.div Float32'.mul BinaryFloat.Bdiv", "unfold Target.Format.div Target.Format.mul BinaryFloat.Bdiv")],
    },
    "Selection": {"regexes": ORACLE},
    "Selectionaux": {
        "namespace": "LCC.Backend.Selectionaux",
        "prelude": "\n",
        "edits": [("LCC targets x86-64, so the architecture-dependent `fast_cmove` decision\n"
                   "  is specialized to the existing `Archi.ptr64` definition.",
                   "The architecture-dependent `fast_cmove` decision is the one for ARM."),
                  ("\nopen LCC\n", ""),
                  ("  | .Tint => true\n  | .Tlong => Archi.ptr64\n",
                   "  | .Tint | .Tfloat | .Tsingle => true\n"),
                  ("LCC.Selection.", "Selection.", 2)],
    },
    "Selectionproof": {
        "regexes": ORACLE,
        "edits": [
            ("LCC.Selectionproof.", "Selectionproof.", None)]
            + [(f"exact SelectDivproof.eval_{op} (opsGe",
                "haveI : SelectLongproof.HelpersDeclared (opsGe tprog) := ⟨tprog, rfl, HELPERS⟩\n"
                f"      exact SelectDivproof.eval_{op} (opsGe") for op in ("divls", "divlu", "modls", "modlu")],
    },
}
