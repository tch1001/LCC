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
                Cminortyping RTLgen RTLgenspec Selection Selectionaux ValueDomain ValueAnalysis
                NeedDomain Constprop CSEdomain CSE Deadcode""".split()}
IMPORTS |= {f"LCC.X86.{m}": f"import LCC.ARM.Upper.{m}"
            for m in """SelectOp SelectOpproof SplitLong SplitLongproof SelectLong SelectLongproof
                SelectDiv SelectDivproof ValueAOp ConstpropOp ConstpropOpproof CombineOp
                CombineOpproof NeedOp""".split()}

IMPORTS |= {f"LCC.Cfrontend.{m}": f"import LCC.ARM.Upper.{m}"
            for m in """Ctypes Cop Csyntax Csem Cstrategy Clight SimplExpr SimplExprspec
                SimplLocals Csharpminor Cshmgen Cminorgen Ctyping Initializers""".split()}

# The unverified front end from preprocessed text to CompCert C, with the data
# model and the builtins of the target in place of those of x86-64. Tests and
# lemmas about the x86-64 configuration are left out. The parser is shared.
CPARSER = """Cutil Ceval Checks Cleanup Cprint Elab ExtendedAsm PackedStructs Rename
    StructPassing SwitchNorm Transform Unblock""".split()
IMPORTS |= {f"LCC.Cparser.{m}": f"import LCC.ARM.Upper.Cparser.{m}" for m in CPARSER}
IMPORTS |= {"LCC.Cparser.Machine": "import LCC.ARM.Upper.Cparser.Machine",
            "LCC.X86.Machregsaux": "import LCC.ARM.Upper.Cparser.Machine",
            "LCC.Cfrontend.C2C": "import LCC.ARM.Upper.C2C",
            "LCC.Cfrontend.CPragmas": "import LCC.ARM.Upper.CPragmas",
            "LCC.Backend.AisAnnot": "import LCC.ARM.Upper.AisAnnot",
            "LCC.Debug.DebugInformation": "import LCC.ARM.Upper.DebugInformation"}


def cparser(name, source=None, **more):
    copied = f"Cparser\\.(?:{'|'.join(CPARSER)})\\b|(?:Cfrontend\\.C2C|Cfrontend\\.CPragmas|Debug\\.DebugInformation)\\b"
    # Several names in a line are replaced one at a time.
    qualified = [(rf"(?m)^(?!import)(.*)(?<!Upper\.)\bLCC\.({copied})", r"\1LCC.ARM.Upper.\2")] * 4
    return {"source": source or f"LCC/Cparser/{name}.lean", "untested": True,
            "regexes": [*qualified, (r"(?<![\w.])Machine\.config\b", "Upper.Cparser.Machine.config"),
                        (r"(?m)^open LCC\.Cparser$", "open LCC.Cparser LCC.ARM.Upper.Cparser"),
                        (r"LCC\.Machregsaux\.", "Upper.Machregsaux.")],
            **more}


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

# The syntax of C types and operators is that of the x86-64 front end, so one
# parser and elaborator can serve both.
CTYPES = """signedness intsize floatsize attr noattr type intsize_eq signedness_eq floatsize_eq
    attr_eq type_eq typelist_eq""".split()

# The arithmetic of C, with the NaN results of the target.
CFLOATS = [(r"\(Float\.(add|sub|mul|div) (\S+ \S+)\)", r"(Target.fp64.\1 Conf.cfg.target \2)"),
           (r"\(Float32'\.(add|sub|mul|div) (\S+ \S+)\)", r"(Target.fp32.\1 Conf.cfg.target \2)"),
           (r"\(Float\.(to|of)_single (\S+)\)", r"(Conf.cfg.target.\1_single \2)")]

# Pointers are compared with 32-bit integers, and never with 64-bit ones.
COMPARISONS = [
    ("""      cases hinj₂ <;> simp_all [Archi.ptr64]
      exact sem_cmp_ptr_inj f m m' valid_pointer_inj
        weak_valid_pointer_inj weak_valid_pointer_no_overflow
        valid_different_pointers_inj c v₁ (Vptrofs (ptrofs_of_int si _)) v
        tv₁ (Vptrofs (ptrofs_of_int si _)) hsem hinj₁ (Val.inject_ptrofs f _)
""",
    """      cases hinj₂ with
      | inject_int i =>
          simp_all
          exact sem_cmp_ptr_inj f m m' valid_pointer_inj weak_valid_pointer_inj weak_valid_pointer_no_overflow
            valid_different_pointers_inj c v₁ (Vptrofs (ptrofs_of_int si i)) v tv₁ (Vptrofs (ptrofs_of_int si i)) hsem hinj₁
            (Val.inject_ptrofs f _)
      | inject_ptr b₁ ofs₁ b₂ ofs₂ delta hf heq =>
          simp_all [Archi.ptr64]
          exact sem_cmp_ptr_inj f m m' valid_pointer_inj weak_valid_pointer_inj weak_valid_pointer_no_overflow
            valid_different_pointers_inj c v₁ (.Vptr b₁ ofs₁) v tv₁ (.Vptr b₂ (POfs.add ofs₁ (POfs.repr delta))) hsem hinj₁
            (.inject_ptr _ _ _ _ _ hf rfl)
      | _ => simp_all
"""),
    ("""      cases hinj₁ <;> simp_all [Archi.ptr64]
      exact sem_cmp_ptr_inj f m m' valid_pointer_inj
        weak_valid_pointer_inj weak_valid_pointer_no_overflow
        valid_different_pointers_inj c (Vptrofs (ptrofs_of_int si _)) v₂ v
        (Vptrofs (ptrofs_of_int si _)) tv₂ hsem (Val.inject_ptrofs f _) hinj₂
""",
    """      cases hinj₁ with
      | inject_int i =>
          simp_all
          exact sem_cmp_ptr_inj f m m' valid_pointer_inj weak_valid_pointer_inj weak_valid_pointer_no_overflow
            valid_different_pointers_inj c (Vptrofs (ptrofs_of_int si i)) v₂ v (Vptrofs (ptrofs_of_int si i)) tv₂ hsem
            (Val.inject_ptrofs f _) hinj₂
      | inject_ptr b₁ ofs₁ b₂ ofs₂ delta hf heq =>
          simp_all [Archi.ptr64]
          exact sem_cmp_ptr_inj f m m' valid_pointer_inj weak_valid_pointer_inj weak_valid_pointer_no_overflow
            valid_different_pointers_inj c (.Vptr b₁ ofs₁) v₂ v (.Vptr b₂ (POfs.add ofs₁ (POfs.repr delta))) tv₂ hsem
            (.inject_ptr _ _ _ _ _ hf rfl) hinj₂
      | _ => simp_all
"""),
    ("""          simp_all [Archi.ptr64]
          exact sem_cmp_ptr_inj f m m' valid_pointer_inj
            weak_valid_pointer_inj weak_valid_pointer_no_overflow
            valid_different_pointers_inj c v₁ (.Vptr b₁ ofs₁) v
            tv₁ (.Vptr b₂ (POfs.add ofs₁ (POfs.repr delta))) hsem hinj₁
            (.inject_ptr _ _ _ _ _ hf rfl)
""",
     "          simp_all [Archi.ptr64]\n"),
    ("""          simp_all [Archi.ptr64]
          exact sem_cmp_ptr_inj f m m' valid_pointer_inj
            weak_valid_pointer_inj weak_valid_pointer_no_overflow
            valid_different_pointers_inj c (.Vptr b₁ ofs₁) v₂ v
            (.Vptr b₂ (POfs.add ofs₁ (POfs.repr delta))) tv₂ hsem
            (.inject_ptr _ _ _ _ _ hf rfl) hinj₂
""",
     "          simp_all [Archi.ptr64]\n"),
]

# As in the backend, a block copy does not cross the end of the address space.
MEMCPY = [
    ("      (hsrcAl : 0 < sz → al ∣ POfs.unsigned osrc)\n"
     "      (hdstAl : 0 < sz → al ∣ POfs.unsigned odst)\n",
     "      (hsrcAl : 0 < sz → al ∣ POfs.unsigned osrc ∧ POfs.unsigned osrc + sz ≤ I32.modulus)\n"
     "      (hdstAl : 0 < sz → al ∣ POfs.unsigned odst ∧ POfs.unsigned odst + sz ≤ I32.modulus)\n"),
    ("/-- `Events.extcall_memcpy_ok` memory-injection obligation. -/\n",
     """theorem area_top {f : Meminj} {m m' : Mem} (hinj : Mem.inject f m m') {b b' : Block} {delta sz : Int}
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
                   "namespace Regalloc\n\nderiving instance Inhabited for Loc\n"),
                  # OCaml evaluates the arguments of a constructor from right to left.
                  ("        let targ ← twin_reg arg\n        let tres ← twin_reg res\n",
                   "        let tres ← twin_reg res\n        let targ ← twin_reg arg\n"),
                  ("      return .BA_splitlong (← convert_builtin_arg tyenv hi) (← convert_builtin_arg tyenv lo)",
                   "      let lo ← convert_builtin_arg tyenv lo\n"
                   "      return .BA_splitlong (← convert_builtin_arg tyenv hi) lo"),
                  ("      return .BA_addptr (← convert_builtin_arg tyenv a1) (← convert_builtin_arg tyenv a2)",
                   "      let a2 ← convert_builtin_arg tyenv a2\n"
                   "      return .BA_addptr (← convert_builtin_arg tyenv a1) a2")],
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
    # The optimizations of RTL.
    "ValueDomain": {
        "regexes": [(r"binop_float Float\.(add|sub|mul|div)\n", r"binop_float (Target.fp64.\1 Conf.cfg.target)\n"),
                    (r"binop_single Float32'\.(add|sub|mul|div)\n", r"binop_single (Target.fp32.\1 Conf.cfg.target)\n"),
                    (r"I64\.((?:add|sub|cmpu c) ofs)", r"I32.\1"),
                    (r"(?m)^  cases hptr : Archi\.ptr64 <;> ", "  have hptr : Archi.ptr64 = false := rfl\n  "),
                    (r"plub, hptr,\n( +)Bool\.false_eq_true, ", r"plub, hptr,\n\1Bool.false_eq_true, Bool.not_false, ")],
        "drop": ["cmplu_ptr_diff", "cmplu_ptr_same"],
        "patch": "tools/arm_upper/ValueDomain.lean",
        "edits": [*FLOATS[-2:],
                  ("  cases Archi.ptr64 <;> cases hx <;> cases hy <;>\n    simp only [Val.add, add, ntop2, provenance, plub]",
                   "  cases hx <;> cases hy <;>\n    simp only [Val.add, add, ntop2, provenance, plub, Archi.ptr64, Bool.false_eq_true, if_false]"),
                  ("       | exact .vmatch_ifptr_p _ _ _ (psub_sound _ (by assumption))\n",
                   "       | exact .vmatch_ifptr_p _ _ _ (psub_sound _ (by assumption))\n"
                   "       | exact .vmatch_ifptr_p _ _ _ (poffset_sound (by assumption))\n"),
                  ("    (all_goals (repeat' first | split)\n",
                   "    (all_goals try exact .vmatch_ifptr_p _ _ _ (pmatch_lub_l (poffset_sound (by assumption)))\n"
                   "     all_goals (repeat' first | split)\n"),
                  ("Mint32 | Many32 => exact .vmatch_num_i i (poffset p)\n  case Mint64 => exact .vmatch_ifptr_undef p\n",
                   "Mint32 | Many32 => exact .vmatch_ifptr_i i p\n  case Mint64 => exact .vmatch_num_undef (poffset p)\n"),
                  *[(f"      | Vundef | Vint _{single} => rfl\n      | Vlong _ | Vfloat _{other} | Vptr _ _ =>\n",
                     f"      | Vundef | Vint _{single} | Vptr _ _ => rfl\n      | Vlong _ | Vfloat _{other} =>\n")
                    for single, other in (("", " | Vsingle _"), (" | Vsingle _", ""))],
                  ("      | Vptr _ _ => simp [Val.load_result, Archi.ptr64]\n      | Vint _ | Vfloat _ | Vsingle _ =>\n",
                   "      | Vint _ | Vfloat _ | Vsingle _ | Vptr _ _ =>\n"),
                  ("size_chunk chunk ≤ I64.modulus", "size_chunk chunk ≤ I32.modulus"),
                  ("I64.unsigned_range_2 ofs", "I32.unsigned_range_2 ofs")],
    },
    "ValueAnalysis": {},
    # x + x = x * 2 and commutativity, from the start of the x86-64 file, for the
    # operations with the target's NaN results.
    "FloatAlgebra": {
        "source": "LCC/X86/ConstpropOpproof.lean",
        "imports": ["LCC.ARM.Upper.Values", "LCC.Flocq.FloatConv"],
        "cut": [("import LCC.X86.ConstpropOp\n", "\nnamespace LCC\n"),
                ("namespace ConstpropOpproof\n", "end LCC\n")],
        "prelude": """
def FP64.add [Conf] (x y : Float) : Float := Target.fp64.add Conf.cfg.target x y
def FP64.mul [Conf] (x y : Float) : Float := Target.fp64.mul Conf.cfg.target x y
def FP32.add [Conf] (x y : Float32') : Float32' := Target.fp32.add Conf.cfg.target x y
def FP32.mul [Conf] (x y : Float32') : Float32' := Target.fp32.mul Conf.cfg.target x y
abbrev FP64.binop_nan [Conf] := Target.fp64.binop_nan Conf.cfg.target
abbrev FP32.binop_nan [Conf] := Target.fp32.binop_nan Conf.cfg.target
abbrev FP64.of_int := Float.of_int
abbrev FP32.of_int := Float32'.of_int

variable [Conf]
set_option linter.unusedSectionVars false
-- The proofs name the definitions of both formats.
set_option linter.unusedSimpArgs false
""",
        "regexes": [(r"(?<![\w.])cons_pl\b", "Float.cons_pl, Float32'.cons_pl"),
                    (r"simp only \[add, mul, ", "simp only [add, mul, Target.Format.add, Target.Format.mul, "),
                    (r"  rw \[hnan\]", "  simp only [binop_nan] at hnan\n  rw [hnan]"),
                    (r"(?<!only )\[((?:BinaryFloat\.is_nan, )?)(add, )?mul, ",
                     r"[\1\2mul, Target.Format.add, Target.Format.mul, Target.fp64, Target.fp32, "),
                    (r"binop_nan, (Float\.cons_pl)", r"Target.Format.binop_nan, \1"),
                    (r"Archi\.choose_nan_(64|32)", "Target.choose_nan_idem")],
        "edits": [("namespace Float\n", "namespace FP64\n"), ("end Float\n", "end FP64\n"),
                  ("namespace Float32'\n", "namespace FP32\n"), ("end Float32'\n", "end FP32\n")],
    },
    "Constprop": {"regexes": ORACLE},
    "Constpropproof": {"regexes": ORACLE + [(r"\bI64\.(unsigned_range_2|eq_true|eq_false)", r"I32.\1")]},
    "NeedDomain": {"patch": "tools/arm_upper/NeedDomain.lean",
                   "edits": [("I64.unsigned_range_2 ofs", "I32.unsigned_range_2 ofs")]},
    "Deadcode": {},
    "Deadcodeproof": {"regexes": OFFSETS},
    "CSEdomain": {"edits": [("""        simp [Val.cmplu_bool, Archi.ptr64] at hcmp
        obtain ⟨_, hcmp⟩ := hcmp
        cases c <;>
          simp_all [POfs.cmpu, I64.cmpu, I64.eq, I64.ltu,
            BitVec.ult_eq_decide]
""", "        simp [Val.cmplu_bool, Archi.ptr64] at hcmp\n")]},
    "CSE": {"regexes": OFFSETS},
    "CSEproof": {
        "regexes": [*OFFSETS, (r"\bLCC\.((?:set_reg|regs|set_res)_lessdef)", r"LCC.ARM.Upper.\1")],
        "edits": [("namespace CSEproof\n", """
private theorem eval_addressing_Ainstack {F V : Type} (ge : Genv.T F V) (sp : Val) (ofs : Ptrofs) :
    eval_addressing ge sp (.Ainstack ofs) [] = some (Val.offset_ptr sp ofs) := rfl

namespace CSEproof
"""),
                  ("eval_addressing_Ainstack_inv ge\n", "eval_addressing_Ainstack_inv\n", 2)],
    },
    # The C front end.
    "Ctypes": {
        "source": "LCC/Cfrontend/Ctypes.lean",
        "imports": ["LCC.Cfrontend.Ctypes"],
        "drop_ranges": [("signedness", "typelist_eq")],
        "share": """attr_of_type change_attributes remove_attributes attr_union merge_attributes
            bitsize_intsize struct_or_union member members composite_definition name_member type_member
            member_is_padding name_composite_def composite_def_eq composite composite_env bitfield
            type_int32s type_bool typeconv default_argument_conversion""".split(),
        "regexes": [(r"(?m)^open (struct_or_union|member|composite_definition|bitfield)$", r"open LCC.Ctypes.\1"),
                    (r"(?<![\w.])(struct_or_union\.Union|composite\.mk)\b", r"LCC.Ctypes.\1"),
                    (r"\bLCC\.((?:link_)?linkorder|(?:link_)?match_program(?:_gen)?)\b", r"LCC.ARM.Upper.\1")],
        "edits": [("exact align_attr_two_p _ _ ⟨3, rfl⟩\n  | Tarray", "exact align_attr_two_p _ _ ⟨2, rfl⟩\n  | Tarray"),
                  ("\nnamespace Ctypes\n", f"\nnamespace Ctypes\n\nexport LCC.Ctypes ({' '.join(CTYPES)})\n"
                   "open LCC.Ctypes.signedness LCC.Ctypes.intsize LCC.Ctypes.floatsize LCC.Ctypes.type\n")],
    },
    "Cop": {
        "source": "LCC/Cfrontend/Cop.lean",
        "imports": ["LCC.Cfrontend.Cop"],
        "share": ["unary_operation", "binary_operation", "incr_or_decr"],
        "regexes": [*CFLOATS,
                    (r"(POfs\.(?:add|sub) ofs₁ \()I64\.mul", r"\1I32.mul"),
                    (r"I64(\.divs \(POfs\.sub)", r"I32\1"),
                    (r"sz ≤ I64\.max_signed", "sz ≤ I32.max_signed"),
                    (r"cast_case_l2bool\.inject_ptr", "cast_case_i2bool.inject_ptr")],
        "edits": [("simp only [cmp_ptr, Archi.ptr64, if_true] at hsem ⊢", "simp only [cmp_ptr, Archi.ptr64, Bool.false_eq_true, if_false] at hsem ⊢"),
                  ("cases hb : Val.cmplu_bool", "cases hb : Val.cmpu_bool"),
                  ("Val.cmplu_bool_inject", "Val.cmpu_bool_inject"),
                  *COMPARISONS,
                  ("theorem sem_binarith_inject\n", "set_option maxHeartbeats 1000000 in\ntheorem sem_binarith_inject\n"),
                  ("    | exact .val_casted_long_ptr _ _ _ rfl\n    | exact .val_casted_ptr_long _ _ _ _ rfl\n",
                   "    | exact .val_casted_int_ptr _ _ _ rfl\n    | exact .val_casted_ptr_int _ _ _ _ rfl\n"),
                  ("  | val_casted_int_ptr n ty a hptr => simp [Archi.ptr64] at hptr\n"
                   "  | val_casted_ptr_int b ofs si a hptr => simp [Archi.ptr64] at hptr\n"
                   "  | val_casted_long_ptr n ty a hptr =>\n      simp [sem_cast, classify_cast, Archi.ptr64]\n"
                   "  | val_casted_ptr_long b ofs si a hptr =>\n      simp [sem_cast, classify_cast, Archi.ptr64]\n",
                   "  | val_casted_int_ptr n ty a hptr => simp [sem_cast, classify_cast, Archi.ptr64]\n"
                   "  | val_casted_ptr_int b ofs si a hptr => simp [sem_cast, classify_cast, Archi.ptr64]\n"
                   "  | val_casted_long_ptr n ty a hptr => simp [Archi.ptr64] at hptr\n"
                   "  | val_casted_ptr_long b ofs si a hptr => simp [Archi.ptr64] at hptr\n")],
    },
    "Csyntax": {"source": "LCC/Cfrontend/Csyntax.lean"},
    # A structure is copied with the memcpy of MEMCPY.
    "Csem": {
        "source": "LCC/Cfrontend/Csem.lean",
        "regexes": [(r"\((hsrcAlign|hdstAlign) : (alignof_blockcopy ge ty ∣ (POfs\.unsigned ofs'?))\)",
                     r"(\1 : \2 ∧\n        \3 + sizeof ge ty ≤ I32.modulus)")],
    },
    "Clight": {
        "source": "LCC/Cfrontend/Clight.lean",
        "regexes": [(r"\((hsrcAlign|hdstAlign) : sizeof ce ty > 0 →\n        (alignof_blockcopy ce ty ∣ (POfs\.unsigned ofs'?))\)",
                     r"(\1 : 0 < sizeof ce ty →\n        \2 ∧ \3 + sizeof ce ty ≤ I32.modulus)")],
    },
    "Csharpminor": {"source": "LCC/Cfrontend/Csharpminor.lean"},
    "Cminorgen": {"source": "LCC/Cfrontend/Cminorgen.lean"},
    "Cminorgenproof": {"source": "LCC/Cfrontend/Cminorgenproof.lean", "regexes": OFFSETS},
    "Cstrategy": {"source": "LCC/Cfrontend/Cstrategy.lean",
                  "edits": [("exact @imm_safe.rec _ ge e", "exact @imm_safe.rec _ _ ge e")]},
    "Ctyping": {
        "source": "LCC/Cfrontend/Ctyping.lean",
        "regexes": [*CFLOATS,
                    (r"\.wt_val_long_pointer _ _ _ rfl", ".wt_val_int_pointer _ _ _ rfl"),
                    (r"\.wt_val_ptr_long _ _ _ _ rfl", ".wt_val_ptr_int _ _ _ _ rfl"),
                    (r"(POfs\.sub ofs\s+\()I64\.mul", r"\1I32.mul"),
                    (r"(econst_ptr_(?:int|long), Archi\.ptr64, )↓reduceIte", r"\1Bool.false_eq_true, ↓reduceIte")],
        "edits": [("@type_combine_cast (typeconv t1)", "@type_combine_cast _ (typeconv t1)"),
                  *[(f"      cases {v} <;> simp [Archi.ptr64] at hsem\n      · exact cmp_ptr_wt hsem\n",
                     f"      cases {v} <;> simp [Archi.ptr64] at hsem\n      all_goals exact cmp_ptr_wt hsem\n", 2)
                    for v in ("v2", "v1")],
                  ("      all_goals exact cmp_ptr_wt hsem\n      · exact cmp_ptr_wt hsem\n",
                   "      all_goals exact cmp_ptr_wt hsem\n", 2),
                  ("            exact .wt_val_long _ .Signed noattr\n", "            exact .wt_val_int _ .I32 .Signed noattr trivial\n"),
                  ("exact .wt_Eval _ _ (.wt_val_long _ .Unsigned noattr)",
                   "exact .wt_Eval _ _ (.wt_val_int _ .I32 .Unsigned noattr trivial)", 2),
                  ("      exact cast_int_bool_of_wt n sg hn\n", "      all_goals exact cast_int_bool_of_wt n sg hn\n"),
                  *[(f"  | wt_val_{old} hptr =>\n      simp [Archi.ptr64] at hptr\n",
                     f"  | wt_val_{old} hptr =>\n      cases t1\n      all_goals try cases ‹intsize›\n      all_goals try cases ‹floatsize›\n"
                     "      all_goals simp [sem_cast, classify_cast, Archi.ptr64]\n")
                    for old in ("ptr_int b ofs sg a", "int_pointer n ty a")],
                  ("  | wt_val_ptr_long b ofs sg a hptr =>\n      cases t1\n      all_goals try cases ‹floatsize›\n"
                   "      all_goals simp [sem_cast, classify_cast, Archi.ptr64]\n",
                   "  | wt_val_ptr_long b ofs sg a hptr => cases hptr\n"),
                  ("  | wt_val_long_pointer n ty a hptr =>\n      cases t1 <;> simp [sem_cast, classify_cast, Archi.ptr64]\n",
                   "  | wt_val_long_pointer n ty a hptr => cases hptr\n")],
    },
    "SimplExpr": {"source": "LCC/Cfrontend/SimplExpr.lean"},
    "SimplExprspec": {"source": "LCC/Cfrontend/SimplExprspec.lean"},
    "SimplExprproof": {"source": "LCC/Cfrontend/SimplExprproof.lean"},
    "SimplLocals": {"source": "LCC/Cfrontend/SimplLocals.lean"},
    "SimplLocalsproof": {
        "source": "LCC/Cfrontend/SimplLocalsproof.lean",
        "regexes": OFFSETS,
        "edits": [("  unfold Vptrofs\n  split\n  · exact .inject_long _\n  · exact .inject_int _\n", "  exact .inject_int _\n"),
                  ("      simp [Mptr, hptr, Val.load_result]\n  | val_casted_ptr_long b ofs si a hptr =>\n"
                   "      simp [access_mode] at hmode\n      subst chunk\n      simp [Val.load_result, hptr]\n",
                   "      cases hptr\n  | val_casted_ptr_long b ofs si a hptr => cases hptr\n"),
                  ("(hsrcAlign hpos) hfsrc", "(hsrcAlign hpos).1 hfsrc"),
                  ("(hdstAlign hpos) hfdst", "(hdstAlign hpos).1 hfdst"),
                  ("(fun _ => hsrcAlign') (fun _ => hdstAlign') hsep'",
                   "(fun _ => ⟨hsrcAlign', by rw [hsrcAddr]; exact area_top hinj hfsrc hpos hrSrc (hsrcAlign hpos).2⟩)\n"
                   "                (fun _ => ⟨hdstAlign', by rw [hdstAddr]; exact area_top hinj hfdst hpos hrDst (hdstAlign hpos).2⟩)\n"
                   "                hsep'")],
    },
    "Cshmgen": {"source": "LCC/Cfrontend/Cshmgen.lean"},
    "Cshmgenproof": {
        "source": "LCC/Cfrontend/Cshmgenproof.lean",
        "drop": ["ptrofs_of_int_eq_cast_int_long"],
        "patch": "tools/arm_upper/Cshmgenproof.lean",
        "regexes": [*CFLOATS,
                    (r"\bLCC\.link_(match_program|fundef)\b", r"LCC.ARM.Upper.link_\1"),
                    # A bit field lies at first_bit, which depends on the byte order.
                    (r"pos width carrier hpos hwidth\.1 hfit32",
                     "(first_bit sz pos width) width carrier hrange.1.1 hwidth.1 hfirst32"),
                    (r"\(I32\.shru carrier \(I32\.repr pos\)\) := by",
                     "(I32.shru carrier (I32.repr (first_bit sz pos width))) := by"),
                    (r"simpa \[first_bit, Archi\.big_endian\] using hcore", "exact hcore")],
        "edits": [("          have hfit32 : pos + width ≤ 32 := by omega\n          have hamount₂",
                   "          have hfirst32 : first_bit sz pos width + width ≤ 32 := by\n"
                   "            unfold first_bit; split <;> omega\n          have hamount₂"),
                  ("      cases v <;> simp [sem_cast, hcase, Archi.ptr64] at hcast\n      cases hcast\n"
                   "      exact make_cmpu_ne_zero_correct ge heval\n",
                   "      cases v <;> simp [sem_cast, hcase, Archi.ptr64] at hcast\n"
                   "      · cases hcast\n        exact make_cmpu_ne_zero_correct ge heval\n"
                   "      · obtain ⟨hweak, rfl⟩ := hcast\n        exact make_cmpu_ne_zero_correct_ptr ge heval rfl hweak\n"),
                  # A pointer is compared with a 32-bit zero, and is never the value of a 64-bit integer.
                  ("""        simp [sem_cast, hcase, Archi.ptr64] at hcast
        rcases hcast with ⟨hweak, hv'⟩
        cases hv'
        have hweak' : Val.weak_valid_ptr (Mem.valid_pointer m) block
            (POfs.unsigned ofs) = true := by
          simpa [Val.weak_valid_ptr, Mem.weak_valid_pointer] using hweak
        apply Csharpminor.EvalExpr.eval_Ebinop heval
          (make_longconst_correct ge I64.zero e le m)
        simp [Cminor.eval_binop, Val.cmplu, Val.cmplu_bool, Archi.ptr64,
          hweak', Val.cmp_different_blocks, Val.of_bool, I64.eq_true,
          Vone, Vtrue]
""", "        simp [sem_cast, hcase, Archi.ptr64] at hcast\n"),
                  ("      | Vptr block ofs => simp [bool_val, hclass, Archi.ptr64] at hbool\n",
                   """      | Vptr block ofs =>
          simp [bool_val, hclass, Archi.ptr64] at hbool
          rcases hbool with ⟨hweak, rfl⟩
          refine ⟨Vone, ?_, ?_⟩
          · simpa only [make_boolean, hclass] using make_cmpu_ne_zero_correct_ptr ge heval rfl hweak
          · simpa [Vone] using normalized_bool_of_val false
"""),
                  ("""          simp [bool_val, hclass, Archi.ptr64] at hbool
          rcases hbool with ⟨hweak, rfl⟩
          refine ⟨Vone, ?_, ?_⟩
          · simp only [make_boolean, hclass]
            have hweak' : Val.weak_valid_ptr (Mem.valid_pointer m) block
                (POfs.unsigned ofs) = true := by
              simpa [Val.weak_valid_ptr, Mem.weak_valid_pointer] using hweak
            apply Csharpminor.EvalExpr.eval_Ebinop heval
              (make_longconst_correct ge I64.zero e le m)
            simp [Cminor.eval_binop, Val.cmplu, Val.cmplu_bool, Archi.ptr64,
              hweak', Val.cmp_different_blocks, Val.of_bool, I64.eq_true,
              Vone, Vtrue]
          · simpa [Vone] using normalized_bool_of_val false
""", "          simp [bool_val, hclass, Archi.ptr64] at hbool\n"),
                  ("""          simp [sem_notbool, bool_val, hclass, Archi.ptr64] at hsem
          rcases hsem with ⟨hweak, hv⟩
          have hweak' : Val.weak_valid_ptr (Mem.valid_pointer m) block
              (POfs.unsigned ofs) = true := by
            simpa [Val.weak_valid_ptr, Mem.weak_valid_pointer] using hweak
          cases hv
          apply Csharpminor.EvalExpr.eval_Ebinop heval
            (make_longconst_correct ge I64.zero e le m)
          simp [Cminor.eval_binop, Val.cmplu, Val.cmplu_bool, Archi.ptr64,
            hweak', Val.cmp_different_blocks, Val.of_bool, I64.eq_true,
            Vfalse]
""", "          simp [sem_notbool, bool_val, hclass, Archi.ptr64] at hsem\n"),
                  ("""              Val.of_optbool, Val.of_bool, Vtrue, Vfalse, hzero]
      | Vptr block ofs =>
          simp [sem_notbool, bool_val, hclass, Archi.ptr64] at hsem
""", """              Val.of_optbool, Val.of_bool, Vtrue, Vfalse, hzero]
      | Vptr block ofs =>
          simp [sem_notbool, bool_val, hclass, Archi.ptr64] at hsem
          rcases hsem with ⟨hweak, hv⟩
          have hweak' : Val.weak_valid_ptr (Mem.valid_pointer m) block
              (POfs.unsigned ofs) = true := by
            simpa [Val.weak_valid_ptr, Mem.weak_valid_pointer] using hweak
          cases hv
          apply Csharpminor.EvalExpr.eval_Ebinop heval
            (make_intconst_correct ge I32.zero e le m)
          show some (Val.cmpu _ _ _ _) = _
          rw [Val.cmpu, cmpu_null_ptr _ hweak']
          rfl
"""),
                  ("""              (make_longconst_correct (tge tprog) (I64.repr delta) te le m)
            simp [Cminor.eval_binop, Val.addl, Archi.ptr64,
              POfs.of_int64_eq, POfs.repr]
""", """              (make_intconst_correct (tge tprog) (I32.repr delta) te le m)
            rfl
""", 2),
                  ],
    },
    "Initializers": {"source": "LCC/Cfrontend/Initializers.lean"},
    "AisAnnot": cparser("AisAnnot", "LCC/Backend/AisAnnot.lean"),
    "DebugInformation": cparser("DebugInformation", "LCC/Debug/DebugInformation.lean",
                                edits=[("open Cparser\nopen Cparser.Cutil\nopen DebugTypes\n",
                                        "open LCC.Cparser LCC.ARM.Upper.Cparser\nopen LCC.ARM.Upper.Cparser.Cutil\n"
                                        "open LCC.Debug LCC.Debug.DebugTypes\n"),
                                       ("Int × BuiltinArg Int", "Int × LCC.BuiltinArg Int", None)]),
    "CPragmas": cparser("CPragmas", "LCC/Cfrontend/CPragmas.lean",
                        **{"namespace": "LCC.Cfrontend.CPragmas", "as": "Cfrontend.CPragmas"}),
    # The builtins of the target are in Cparser/Machine.lean.
    "C2C": cparser("C2C", "LCC/Cfrontend/C2C.lean", drop=["pragmaScopeCheck"],
                   cut=[("/-! ## Processor-dependent builtins (`x86/CBuiltins.ml`) -/\n",
                         "/-! ## The builtin environment -/")],
                   edits=[("open LCC.Debug\n", "open LCC.Debug LCC.ARM.Upper.Debug\n"),
                          ("open LCC.Ctypes LCC.Csyntax LCC.Cop\n",
                           "open LCC.ARM.Upper.Ctypes LCC.ARM.Upper.Csyntax LCC.ARM.Upper.Cop\n")]),
    # In the source, the passes come with the parser.
    "FrontendHook": cparser("FrontendHook", "LCC/Driver/FrontendHook.lean",
                            namespace="LCC.Driver.FrontendHook",
                            imports=[f"LCC.ARM.Upper.Cparser.{m}" for m in
                                     ("Unblock", "SwitchNorm", "PackedStructs", "StructPassing", "Rename")]),
} | {f"Cparser/{m}": cparser(m, **{"namespace": f"LCC.Cparser.{m}", "as": f"Cparser.{m}"})
     for m in CPARSER}
# In the source the names of Cabs.lean take precedence over those of C.lean,
# because they are in the enclosing namespace.
MODULES["Cparser/Elab"]["prelude"] = PRELUDE + """
namespace Cparser
export LCC.Cparser (string char_code loc floatInfo encoding structOrUnion typeSpecifier storage
  cvspec funspec spec_elem decl_type parameter field_group name init_name binary_operator
  unary_operator expression constant init_expression initwhat attribute' gcc_attribute
  gcc_attribute_word init_name_group name_group type_name generic_assoc asm_operand asm_flag
  definition statement for_clause isStatic isExtern isInline isTypedef get_definitionloc
  get_statementloc string_of_loc format_loc)
end Cparser
"""
# The AArch64 copy corrects the same two defects of the source: %[name] was
# not recognised, and `return` left the whole function, so that a call of an
# undeclared function was replaced by the function's name.
MODULES["Cparser/ExtendedAsm"]["edits"] = [("x86_hooks", "arm_hooks", None),
                                           ('s!"0({argument})"', 's!"[{argument}, #0]"'),
                                           ("  | c :: rest =>\n      if is_identifier_start c then",
                                            "  | '[' :: c :: rest =>\n      if is_identifier_start c then"),
                                           ("        none\n  | [] => none", "        none\n  | _ => none")]
# The names of upstream continue after those of the program. In the source they
# start at 1, so that a new `_res` could be taken for a global variable `_res`.
MODULES["Cparser/StructPassing"]["edits"] = [("""def program (p : program) : program :=
  programWithConfig {} p
""", """/-- The largest number of a variable, for new names that differ from all. -/
def lastStamp (p : program) : Nat :=
  (p.flatMap fun d => match d.gdesc with
    | .Gdecl (.mk _ x _ _) => [x]
    | .Gfundef f => f.fd_name :: f.fd_params.map (·.1) ++ f.fd_locals.map fun (.mk _ x _ _) => x
    | .Genumdef _ _ items => items.map (·.1)
    | _ => []).foldl (fun n x => max n x.stamp) 0

def program (p : program) : program :=
  programWithConfig { initialGensym := { next := lastStamp p } } p
""")]
MODULES["Cparser/Elab"]["edits"] = [
    ("return (⟨.EVar id, ty⟩, env)\n            else elabExprFuel",
     "pure (⟨.EVar id, ty⟩, env)\n            else elabExprFuel")]
