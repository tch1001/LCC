"""AArch64 parameters for tools/specialise.py."""
import re

NAME = "AArch64"

# The calling convention depends on the ABI (AAPCS64 or Apple), a local
# instance without a default, as in the existing AArch64 modules.
PRELUDE = """
variable [abi : ABI]
set_option linter.unusedSectionVars false
"""

# Modules specialised here or already written for the target. LCC.Lib,
# LCC.Common, Kildall and Registers do not mention the architecture.
IMPORTS = {
    f"LCC.Backend.{m}": f"import LCC.AArch64.{m}"
    for m in """LTL Lineartyping Conventions Locations Debugvar CleanupLabels
        Linearize Tunneling RTL RTLtyping Liveness Allocation XTL Splitting IRC
        Regalloc Renumber Unusedglob Tailcall Inlining Inliningspec Cminor CminorSel RTLgen
        RTLgenspec Cminortyping Selection ValueDomain ValueAnalysis NeedDomain Constprop
        CSEdomain CSE Deadcode""".split()
}
IMPORTS["LCC.X86.Machregs"] = "import LCC.AArch64.Machregs"
IMPORTS["LCC.X86.Conventions1"] = "import LCC.AArch64.Conventions"
IMPORTS |= {f"LCC.Cfrontend.{m}": f"import LCC.AArch64.{m}"
            for m in """Cop Csem Cstrategy Ctyping Clight Csharpminor SimplExpr SimplExprspec
                SimplLocals Cshmgen Cminorgen Initializers Cexec""".split()}
IMPORTS |= {f"LCC.X86.{m}": f"import LCC.AArch64.{m}"
            for m in """SelectOp SelectLong SelectDiv SplitLong SelectOpproof SplitLongproof
                SelectLongproof SelectDivproof ValueAOp ConstpropOp ConstpropOpproof CombineOp
                CombineOpproof NeedOp""".split()}
IMPORTS["LCC.X86.Archi"] = "import LCC.AArch64.Archi"
IMPORTS["LCC.X86.SelectLong"] += "\nimport LCC.AArch64.SplitLong"
IMPORTS["LCC.X86.Op"] = "import LCC.AArch64.OpCompat\nimport LCC.AArch64.ExternalCalls"
IMPORTS["LCC.Common.Builtins"] = "import LCC.AArch64.Builtins"
# Here LTL depends on Linear rather than the reverse, and re-exports the
# operator and external-call lemmas.
IMPORTS["LCC.Backend.Linear"] = "import LCC.AArch64.LTL"

REGEXES = [
    # Cminor and Cop have their syntax in LCC and their semantics here.
    (r"(?m)^(open .*)(?<!\.)\b(Cminor|Cop)\b(?!\.)", r"\1AArch64.\2"),
    # The ABI selects the argument locations.
    (r"(?<![\w.])loc_arguments(_acceptable)? (?=[(\w])", r"loc_arguments\1 abi.kind "),
    (r"(?<![\w.])(parameter|return_value)_needs_normalization (?=[(\w])",
     r"\1_needs_normalization abi.kind "),
    # The proof for x86-64 takes the program instead of its global environment.
    (r"(S(?:elect|plit)Longproof\.eval_\w+) tprog ", r"\1 (Genv.globalenv tprog) "),
    # Same lemmas with another order or number of explicit arguments.
    (r"(type_of_operation_sound \w+) (\w+) (\([^()]*\)|\w+) (\w+)", r"\1 \4 \2 \3"),
    (r"is_move_operation_correct \w+ \w+ \w+ (\w+)", r"is_move_operation_correct \1"),
]

# The front end reads the data model from the shared libraries: LCC.Archi and
# the Archi of the target are equal by computation. The ABI matters only
# where narrow arguments and results are normalised.
SHARED_ARCHI = [(r"(?<![\w.])Archi\.", "LCC.Archi.")]
FRONT = {"dir": "LCC/Cfrontend", "prelude": "\n", "regexes": SHARED_ARCHI}


# The unverified front end from preprocessed text to CompCert C. The copies
# read the machine description and the builtins of the target; both depend on
# the ABI. Tests and lemmas about the x86-64 configuration are left out. The
# parser is shared: only Parse.transform_program, which the driver does not
# use, depends on the target.
CPARSER = """Cutil Ceval Checks Cleanup Cprint Elab ExtendedAsm PackedStructs Rename
    StructPassing SwitchNorm Transform Unblock""".split()
IMPORTS |= {f"LCC.Cparser.{m}": f"import LCC.AArch64.Cparser.{m}" for m in CPARSER}
IMPORTS["LCC.Cparser.Machine"] = "import LCC.AArch64.Cparser.Machine"
IMPORTS["LCC.X86.Machregsaux"] = "import LCC.AArch64.Cparser.Machine"
IMPORTS["LCC.Cfrontend.C2C"] = "import LCC.AArch64.C2C"
IMPORTS["LCC.Cfrontend.CPragmas"] = "import LCC.AArch64.CPragmas"
IMPORTS["LCC.Backend.AisAnnot"] = "import LCC.AArch64.AisAnnot"
IMPORTS["LCC.Driver.Interp"] = "import LCC.AArch64.Interp"
IMPORTS["LCC.Debug.DebugInformation"] = "import LCC.AArch64.DebugInformation"


def cparser(name, source=None, **more):
    copied = f"Cparser\\.(?:{'|'.join(CPARSER)})\\b|(?:Cfrontend\\.C2C|Cfrontend\\.CPragmas|Debug\\.DebugInformation)\\b"
    # Several names in a line are replaced one at a time.
    qualified = [(rf"(?m)^(?!import)(.*)(?<!AArch64\.)\bLCC\.({copied})", r"\1LCC.AArch64.\2")] * 4
    return {"source": source or f"LCC/Cparser/{name}.lean", "untested": True,
            "regexes": [*qualified, (r"(?<![\w.])Machine\.config\b", "AArch64.Cparser.Machine.config"),
                        (r"(?m)^open LCC\.Cparser$", "open LCC.Cparser LCC.AArch64.Cparser"),
                        (r"LCC\.Machregsaux\.", "AArch64.Machregsaux.")],
            **more}


def float_operations(args, count):
    """Edits that select the target's NaN results in the operations of Cop.v."""
    return [(f"({source}.{op} {args})", f"({new}.{op} {args})", count)
            for source, new in (("Float", "FP64"), ("Float32'", "FP32"))
            for op in ("add", "sub", "mul", "div")]


def float_values(count):
    """Edits that select the target's NaN results in operations on values."""
    return [(f"Val.{op}{ty} ", f"FP{bits}.lift FP{bits}.{op} ", count)
            for ty, bits in (("f", 64), ("fs", 32)) for op in ("add", "sub", "mul", "div")]


# The semantics of external calls looks builtins up without the abbreviation.
BUILTIN_SEL = [('have hlk : lookup_builtin_function "__builtin_sel" sg =',
                'have hlk : lookup_builtin standard_builtin_sig "__builtin_sel" sg standard_builtin_table ='),
               (" lookup_builtin_function,", "", None)]

MODULES = {
    # Corollaries of external_call_spec for the target's builtin semantics.
    "ExternalCalls": {
        "source": "LCC/Common/Events.lean",
        "prelude": "\n",
        "imports": ["LCC.AArch64.Conventions", "LCC.AArch64.Events"],
        "keep": ["external_call_" + s for s in
                 """well_typed_gen symbols_preserved valid_block max_perm readonly
                    mem_extends mem_inject_gen trace_length receptive determ
                    well_typed nextblock mem_inject match_traces
                    deterministic""".split()],
    },
    # The target's Locations was written without the ordering of locations.
    "LocationsOrder": {
        "source": "LCC/Backend/Locations.lean",
        "imports": ["LCC.AArch64.Conventions", "LCC.Lib.Ordered"],
        "from": "/-! ## Total ordering over locations -/",
        # Here a slot size is computed from typesize, not listed.
        "edits": [("IndexedTyp.index, slot_typesize,",
                   "IndexedTyp.index, slot_typesize, typesize,", 2)],
    },
    # LCC.AArch64.Linear already holds the location-set functions of LTL.v.
    "LTL": {
        "drop": ["locset", "call_regs", "return_regs", "undef_caller_save_regs",
                 "reglist", "undef_regs", "destroyed_by_getstack"],
        "edits": [("import LCC.AArch64.Conventions",
                   "import LCC.AArch64.Linear\nimport LCC.AArch64.OpCompat\n"
                   "import LCC.AArch64.ExternalCalls\nimport LCC.AArch64.LocationsOrder")],
    },
    "Debugvar": {},
    "Debugvarproof": {},
    "CleanupLabels": {},
    "CleanupLabelsproof": {},
    "Linearize": {},
    "Linearizeproof": {},
    "Linearizeaux": {},
    "Tunneling": {},
    # The x86-64 proof derives the lessdef lemmas of Op.v inline. For the
    # target they come from OpCompat.
    "Tunnelingproof": {
        "drop_ranges": [("eval_condition_extends", "eval_operation_lessdef")],
    },
    "RTL": {},
    "Liveness": {},
    "RTLtyping": {},
    "Allocation": {},
    # Archi names the target's parameters here. They equal those of the shared
    # libraries by computation, but not syntactically. The cases for targets
    # that split 64-bit integers are vacuous.
    "Allocproof": {
        "proofs": {"addressing_not_long": "absurd hsplit (by decide)"},
        "edits": [
            ("case Vptr => simp [hptr] at hty", "case Vptr => exact absurd hptr (by decide)", 1),
            ("refine ⟨if Archi.ptr64 then", "refine ⟨if LCC.Archi.ptr64 then"),
            ("              cases Archi.ptr64\n", "              cases LCC.Archi.ptr64\n"),
            ("cases hb : Archi.big_endian <;> simpa [hb] using hstore₁", "exact hstore₁"),
            ("cases hb : Archi.big_endian <;> simpa [hb] using hstore₂", "exact hstore₂"),
            ("eval_offset_addressing (", "eval_offset_addressing_32 (", 3),
        ],
    },
    # The untrusted allocator behind the validator. Its debugging trace and
    # the tests with x86-64 registers are left out; tests/AArch64Rtl.lean has
    # tests for the target.
    "XTL": {"edits": [("LCC.is_stack_reg r", "AArch64.is_stack_reg r")]},
    "Splitting": {},
    "IRC": {
        "cut": [("/-- Runtime representation of a `Machregs.mreg`",
                 "/-- Runtime representation of an `AST.typ`"),
                ("/-! ## Deterministic parity guards -/", "end IRC\n")],
        "edits": [("/-- Runtime representation of an `AST.typ`. -/",
                   "/-- Constant constructors, numbered in the order of `aarch64/Machregs.v`. -/\n"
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
    "Unusedglob": {},
    # The lemmas on the evaluation of x86-64 operators are not used.
    "Unusedglobproof": {
        "cut": [("/-! ### Injection compatibility of x86 evaluations", "end Soundness\n")],
        "edits": [("⟨if Archi.ptr64 then", "⟨if LCC.Archi.ptr64 then"),
                  ("      cases Archi.ptr64\n", "      cases LCC.Archi.ptr64\n")],
    },
    "Tailcall": {},
    "Tailcallproof": {
        "drop_ranges": [("eval_condition_extends", "eval_operation_lessdef")],
    },
    # Independent of the ABI. A [csimp] theorem admits no further argument.
    "Inlining": {"prelude": "\n"},
    "Inliningspec": {},
    "Inliningproof": {"edits": [("Archi.ptr64", "LCC.Archi.ptr64", 2)]},
    "Inliningaux": {},
    # The syntax and the states of Cminor do not depend on the target. The
    # semantics does: NaN results and builtin functions differ.
    "Cminor": {
        "imports": ["LCC.Backend.Cminor", "LCC.AArch64.ExternalCalls", "LCC.AArch64.Floats"],
        "prelude": "\n",
        "cut": [("/-! ## Alternate big-step operational semantics -/", "end Cminor\n")],
        "share": """Constant UnaryOperation BinaryOperation Expr Label Stmt Function fundef program
            funsig genv env set_params set_locals set_optvar Cont State eval_constant call_cont
            is_call_cont find_label InitialState FinalState""".split(),
        "edits": [(f"Val.{op}{ty} arg₁ arg₂", f"FP{bits}.lift FP{bits}.{op} arg₁ arg₂")
                  for ty, bits in (("f", 64), ("fs", 32)) for op in ("add", "sub", "mul", "div")]
            + [(f"Val.{op} arg", f"{op} arg") for op in ("singleoffloat", "floatofsingle")],
    },
    "CminorSel": {"prelude": "\n", "edits": [("\ninfixr:60", "\nscoped infixr:60")]},
    "RTLgen": {},
    "RTLgenspec": {},
    "RTLgenproof": {"edits": [("Archi.ptr64", "LCC.Archi.ptr64", 2)]},
    "RTLgenaux": {},
    "Cminortyping": {
        "prelude": "\n",
        "edits": [("Val.singleoffloat, Val.floatofsingle,", "singleoffloat, floatofsingle,"),
                  ("Val.addf, Val.subf, Val.mulf, Val.divf,", "FP64.lift,"),
                  ("Val.addfs, Val.subfs, Val.mulfs, Val.divfs,", "FP32.lift,"),
                  ("Archi.ptr64", "LCC.Archi.ptr64", 4)],
    },
    # 64-bit integers are not split. What remains is the interface to the
    # runtime helpers, which Selection requires to be declared, the
    # recognition of constants and the low word.
    "SplitLong": {
        "source": "LCC/X86/SplitLong.lean",
        "imports": ["LCC.AArch64.SelectOp"],
        "keep": ["HelperFunctions", "lowlong", "is_longconst"]
            + [f"sig_{s}" for s in "l_l l_f l_s f_l ll_l li_l".split()],
        "prelude": "\nnamespace SplitLong\n\nopen CminorSel Xtype\n",
        "edits": [("\nend LCC.AArch64\n", "\nend SplitLong\nend LCC.AArch64\n")],
    },
    # As upstream, only constants built from two halves are recognised.
    "SelectDiv": {
        "source": "LCC/X86/SelectDiv.lean",
        "prelude": "\n",
        "edits": [("SelectLong.is_longconst", "SplitLong.is_longconst", None),
                  (" [SplitLong.HelperFunctions]", "", None)],
    },
    # The arithmetic is that of the shared proof. The 64-bit operators, for which
    # that proof has its own lemmas, come from SelectLongproof.
    "SelectDivproof": {
        "source": "LCC/X86/SelectDivproof.lean",
        "prelude": "\n",
        "drop": """eval_andlimm64 eval_addlimm64 eval_oleal1_inv addl_zero_lessdef eval_shllimm64
            val_mull_shl_one eval_mullimm_base64""".split(),
        "proofs": {
            f"eval_{op}64": f"SelectLongproof.eval_{op} ge sp e mem {args}"
            for ops, args in (
                ("longconst", "le n"),
                ("divlu_base divls_base", "le a b x y z ha hb hdiv"),
                ("modlu_base modls_base", "le a b x y z ha hb hmod"),
                ("shrluimm shrlimm mullhu mullhs mullimm", "n le a x ha"),
                ("shrxlimm", "le a n x z ha hshift"),
                ("andl addl subl", "le a x b y ha hb"))
            for op in ops.split()
        } | {"is_longconst64_sound": "SplitLongproof.is_longconst_sound ge sp e mem le a v n hc ha"},
        "edits": [("import LCC.AArch64.SelectOpproof",
                   "import LCC.AArch64.SelectLongproof")]
            + [(f"Val.{op}{ty} x", f"FP{bits}.lift FP{bits}.{op} x", None)
               for ty, bits in (("f", 64), ("fs", 32)) for op in ("mul", "div")]
            + [("    Float.div x y = Float.mul x z", "    FP64.div x y = FP64.mul x z"),
               ("    Float32'.div x y = Float32'.mul x z", "    FP32.div x y = FP32.mul x z"),
               ("unfold Float.div Float.mul BinaryFloat.Bdiv",
                "unfold FP64.div FP64.mul Target.Format.div Target.Format.mul BinaryFloat.Bdiv"),
               ("unfold Float32'.div Float32'.mul BinaryFloat.Bdiv",
                "unfold FP32.div FP32.mul Target.Format.div Target.Format.mul BinaryFloat.Bdiv"),
               ("SelectLong.is_longconst", "SplitLong.is_longconst", None),
               ("variable [SplitLong.HelperFunctions]\n\n", ""),
               (" [SplitLong.HelperFunctions]", "", None)],
    },
    "Selection": {
        "edits": [
            ("  | .BI_platform b, _ => SelectOp.platform_builtin b args\n", ""),
            (".BI_standard (.BI_select ty)", ".BI_select ty"),
            (".BI_standard .BI_fabs", ".BI_fabs", 2),
            # Here the addressing of a symbol depends on its relocation.
            ("def load (chunk", "def load [SelectOp.SymbolRelocationOracle] (chunk"),
            ("def store (chunk", "def store [SelectOp.SymbolRelocationOracle] (chunk")]
            + [(f"SplitLong.{op} arg", f"SelectLong.{op} arg") for op in
               "longuoffloat floatoflongu longuofsingle singleoflongu".split()],
    },
    # Every scalar type has a fast conditional selection here.
    "Selectionaux": {
        "namespace": "LCC.Backend.Selectionaux",
        "prelude": "\n",
        "edits": [("LCC targets x86-64, so the architecture-dependent `fast_cmove` decision\n"
                   "  is specialized to the existing `Archi.ptr64` definition.",
                   "The architecture-dependent `fast_cmove` decision is the one for AArch64."),
                  ("\nopen LCC\n", ""),
                  ("  | .Tint => true\n  | .Tlong => Archi.ptr64\n",
                   "  | .Tint | .Tlong | .Tfloat | .Tsingle => true\n"),
                  ("LCC.Selection.", "Selection.", 2)],
    },
    "Selectionproof": {
        "edits": [
            ("""  cases bf with
  | BI_platform platform =>
      exact SelectOpproof.eval_platform_builtin (opsGe tprog) sp e m platform
        args a values v le (by simpa [Selection.sel_known_builtin] using hselect)
        hargs hsem
  | BI_standard standard =>
      cases standard with
""", "  cases bf with\n"),
            ("(.BI_standard .BI_fabs", "(.BI_fabs", 2),
            ("LCC.Selectionproof.", "Selectionproof.", None),
            ("theorem eval_load {sp", "theorem eval_load [SelectOp.SymbolRelocationOracle] {sp"),
            ("theorem eval_store {sp", "theorem eval_store [SelectOp.SymbolRelocationOracle] {sp")]
            + [("(Genv.globalenv tprog) sp e m HELPERS", "(Genv.globalenv tprog) sp e m", 8)]
            + [(f"SplitLongproof.eval_{op} (Genv.globalenv tprog) hf sp e m le a₁ v₁ v\n"
                "        heval hsem HELPERS",
                f"SelectLongproof.eval_{op} (Genv.globalenv tprog) sp e m le a₁ v₁ v\n"
                "        heval hsem")
               for op in "longuoffloat floatoflongu longuofsingle singleoflongu".split()],
    },
    # Abstract values. The target determines the results of floating-point
    # operations only.
    "ValueDomain": {
        "prelude": "\n",
        "imports": ["LCC.AArch64.Floats"],
        "regexes": SHARED_ARCHI,
        "edits": float_values(1)
            + [(f"[Val.{op}{ty},", f"[FP{bits}.lift,")
               for ty, bits in (("f", 64), ("fs", 32)) for op in ("add", "sub", "mul", "div")]
            + [(f"binop_{kind} {source}.{op}\n", f"binop_{kind} FP{bits}.{op}\n")
               for kind, source, bits in (("float", "Float", 64), ("single", "Float32'", 32))
               for op in ("add", "sub", "mul", "div")]
            + [("(Float.to_single f)", "(Archi.arch.to_single f)"),
               ("(Float.of_single f)", "(Archi.arch.of_single f)"),
               ("(Val.singleoffloat v)", "(AArch64.singleoffloat v)"),
               ("(Val.floatofsingle v)", "(AArch64.floatofsingle v)"),
               ("[Val.singleoffloat,", "[AArch64.singleoffloat,"),
               ("[Val.floatofsingle,", "[AArch64.floatofsingle,"),
               ("def einit_regs :", "def einit_regs [abi : ABI] :"),
               ("theorem ematch_init {bc", "theorem ematch_init [abi : ABI] {bc"),
               ("""                  simpa [RTL.init_regs, einit_regs,
                    parameter_needs_normalization] using
                    (ematch_update hrec hv)
""", """                  by_cases hnorm : parameter_needs_normalization abi.kind t = true
                  · simpa [RTL.init_regs, einit_regs, hnorm] using
                      (ematch_update hrec (hvalues v List.mem_cons_self))
                  · simpa [RTL.init_regs, einit_regs, hnorm] using
                      (ematch_update hrec hv)
""")],
    },
    "ValueAnalysis": {"regexes": SHARED_ARCHI,
                      "imports": ["LCC.AArch64.Builtins", "LCC.AArch64.ExternalCalls"]},
    # x + x = x * 2 and commutativity, from the start of the x86-64 file, for the
    # operations with the target's NaN results.
    "FloatAlgebra": {
        "source": "LCC/X86/ConstpropOpproof.lean",
        "imports": ["LCC.AArch64.Floats", "LCC.Flocq.FloatConv"],
        "prelude": """
abbrev FP64.binop_nan := Target.fp64.binop_nan Archi.arch
abbrev FP32.binop_nan := Target.fp32.binop_nan Archi.arch
abbrev FP64.of_int := Float.of_int
abbrev FP32.of_int := Float32'.of_int

-- The proofs name the definitions of both formats.
set_option linter.unusedSimpArgs false
""",
        "cut": [("import LCC.X86.ConstpropOp\n", "\nnamespace LCC\n"),
                ("namespace ConstpropOpproof\n", "end LCC\n")],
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
    "Constprop": {},
    "Constpropproof": {},
    "NeedDomain": {"regexes": SHARED_ARCHI, "prelude": "\n"},
    "Deadcode": {},
    "Deadcodeproof": {"regexes": SHARED_ARCHI},
    "CSEdomain": {"regexes": SHARED_ARCHI, "prelude": "\n"},
    "CSE": {},
    "CSEproof": {
        "edits": [("namespace CSEproof\n", """
private theorem eval_addressing_Ainstack {F V : Type} (ge : Genv.T F V) (sp : Val) (ofs : Ptrofs) :
    eval_addressing ge sp (.Ainstack ofs) [] = some (Val.offset_ptr sp ofs) := rfl

namespace CSEproof
""")],
    },
    # C. The syntax is shared; the parser and the elaborator produce it.
    "Cop": FRONT | {
        "prelude": """
/-- `Float.of_single` with the NaN results of the target. -/
def FP64.of_single : Float32' → Float := AArch64.Archi.arch.of_single

/-- `Float.to_single` with the NaN results of the target. -/
def FP32.of_double : Float → Float32' := AArch64.Archi.arch.to_single
""",
        "imports": ["LCC.Cfrontend.Cop", "LCC.AArch64.Floats"],
        "share": ["unary_operation", "binary_operation", "incr_or_decr"],
        "edits": float_operations("n₁ n₂", 2) + [
            ("Float.of_single f", "FP64.of_single f", None),
            ("Float.to_single f", "FP32.of_double f", None),
            ("theorem sem_binarith_inject", "set_option maxHeartbeats 400000 in\ntheorem sem_binarith_inject")],
    },
    "Csem": FRONT | {
        "imports": ["LCC.AArch64.Cop", "LCC.AArch64.ExternalCalls", "LCC.AArch64.Builtins"],
        "edits": BUILTIN_SEL + [("(.BI_standard (.BI_select t))", "(.BI_select t)")],
    },
    "Ctyping": FRONT | {
        "edits": BUILTIN_SEL + [("(.BI_standard (.BI_select T))", "(.BI_select T)")],
    },
    "Cstrategy": FRONT,
    "Initializers": FRONT | {"imports": ["LCC.Cfrontend.Csyntax", "LCC.AArch64.Cop"]},
    "Initializersproof": FRONT,
    "Cexec": FRONT | {"edits": [("=> binary_operation.O", "=> LCC.Cop.binary_operation.O", 2)]},
    "Clight": FRONT | {"imports": ["LCC.AArch64.ExternalCalls"]},
    "SimplExpr": FRONT,
    "SimplExprspec": FRONT,
    "SimplExprproof": FRONT,
    "SimplLocals": FRONT | {"prelude": PRELUDE},
    "SimplLocalsproof": FRONT | {"prelude": PRELUDE},
    "Csharpminor": FRONT,
    "Cshmgen": FRONT | {"prelude": PRELUDE},
    "Cshmgenproof": FRONT | {
        "prelude": PRELUDE,
        "edits": float_operations("x y", 1) + [
            ("(Float.to_single n)", "(FP32.of_double n)"),
            ("(Float.of_single n)", "(FP64.of_single n)")],
    },
    "Cminorgen": FRONT,
    "Cminorgenproof": FRONT | {
        "edits": [("Val.singleoffloat, Val.floatofsingle,", "singleoffloat, floatofsingle,"),
                  ("Val.addf, Val.subf,", "FP64.lift, FP32.lift,"),
                  ("Val.mulf, Val.divf, Val.addfs, Val.subfs, Val.mulfs, Val.divfs,", "")],
    },
    "AisAnnot": cparser("AisAnnot", "LCC/Backend/AisAnnot.lean"),
    "DebugInformation": cparser("DebugInformation", "LCC/Debug/DebugInformation.lean",
                                edits=[("open Cparser\nopen Cparser.Cutil\nopen DebugTypes\n",
                                        "open LCC.Cparser LCC.AArch64.Cparser\nopen LCC.AArch64.Cparser.Cutil\n"
                                        "open LCC.Debug LCC.Debug.DebugTypes\n")]),
    # The builtins of the target are in Cparser/Machine.lean.
    "CPragmas": cparser("CPragmas", "LCC/Cfrontend/CPragmas.lean",
                        **{"namespace": "LCC.Cfrontend.CPragmas", "as": "Cfrontend.CPragmas"}),
    "C2C": cparser("C2C", "LCC/Cfrontend/C2C.lean", drop=["pragmaScopeCheck"],
                   cut=[("/-! ## Processor-dependent builtins (`x86/CBuiltins.ml`) -/\n",
                         "/-! ## The builtin environment -/")],
                   edits=[("open LCC.Debug\n", "open LCC.Debug LCC.AArch64.Debug\n"),
                          ('Configuration.system != "macos" && Configuration.system != "cygwin"',
                           "abi.kind == .AAPCS64")]),
    # Defect of the source: the characters of the output stand for bytes, but
    # were counted and printed in UTF-8.
    "Interp": cparser("Interp", "LCC/Driver/Interp.lean",
                      edits=[("(output.toUTF8.size : Int)", "(output.length : Int)"),
                             ("column + output.utf8ByteSize", "column + output.length")]),
    "InterpRuntime": cparser(
        "InterpRuntime", "LCC/Driver/InterpRuntime.lean",
        edits=[("    unless output.isEmpty do IO.print output\n",
                """    match event with
    | .callback _ bytes =>
      (← IO.getStdout).write ⟨(bytes.toList.map fun c => c.toNat.toUInt8).toArray⟩
    | _ => unless output.isEmpty do IO.print output
""")]),
    # In the source, the passes come with the parser.
    "FrontendHook": cparser("FrontendHook", "LCC/Driver/FrontendHook.lean",
                            namespace="LCC.Driver.FrontendHook",
                            imports=[f"LCC.AArch64.Cparser.{m}" for m in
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
MODULES["Cparser/ExtendedAsm"]["edits"] = [("x86_hooks", "aarch64_hooks", None),
                                           ('s!"0({argument})"', 's!"[{argument}]"'),
                                           # Defect of the source: %[name] was not recognised.
                                           ("  | c :: rest =>\n      if is_identifier_start c then",
                                            "  | '[' :: c :: rest =>\n      if is_identifier_start c then"),
                                           ("        none\n  | [] => none", "        none\n  | _ => none")]
# Defect of the source: `return` left the whole function, so that a call of an
# undeclared function was replaced by the function's name.
MODULES["Cparser/Elab"]["edits"] = [
    ("return (⟨.EVar id, ty⟩, env)\n            else elabExprFuel",
     "pure (⟨.EVar id, ty⟩, env)\n            else elabExprFuel")]

# Defect of the source: the pass counted its new names from 1 instead of going on
# from the earlier passes, so that a new `_res` could be a global variable
# `_res` of the program.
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

# From the source text to CompCert C: the semantics of Cabs and of the program
# that Elab produces, the validator between them, preservation by the C-to-C
# passes, and the proofs about C2C. The copies differ from the source in the
# signedness of char, the NaN results and the builtins. Modules that do not
# mention these are shared.
TYPED = """TransformDriverProof CallDriverProof
    ScalarSemantics ScalarMono ScalarShape ScalarFlat ScalarSame ScalarValues ScalarTyping
    ObjectTypes ObjectSemantics ObjectSim ObjectRun ObjectFlat ObjectCall ObjectSame ObjectProgram
    ObjectStart ObjectTransform ObjectDriverProof ObjectLocal ObjectLocalRun ObjectMove
    ObjectAtoms ObjectAtomsRun ObjectLink ObjectLinkProof ObjectLinkAtoms ObjectModel
    ObjectConsole ObjectBuiltin
    ObjectTempFrame ObjectTempLiteral ObjectTempPass ObjectMoves ObjectOrder ObjectHoist ObjectPass ObjectTemp ObjectHide ObjectTempSim ObjectTempMemory ObjectTempExpr ObjectTempStmt
    ObjectTempCall ObjectTempProof ObjectTempAtoms ObjectTempDriver ObjectMode ObjectParts
    ObjectReading ObjectScatter ObjectPlaces ObjectTempScatter ObjectTwin ObjectHeap
    ElabScalarTypes ElabScalarSemantics ElabScalarCheck ElabScalarExprProof ElabScalarStmtProof
    ElabScalarMonotone ElabScalarProof
    ElabObjectTypes ElabObjectPlan ElabObjectSemantics ElabObjectRun ElabObjectUnit ElabObjectCheck
    ElabObjectExprProof ElabObjectInitProof ElabObjectStmtProof ElabObjectFunProof
    ElabObjectProof ElabObjectMonotone ElabObjectComplete""".split()
C2C_PROOFS = """C2CExit C2CExpr C2CAssign C2CUpdate C2CPost C2CStmt C2CProof C2CDirect
    C2CDirectStmt C2CDirectProgram C2CLocalExpr C2CLocalStore C2CLocalUpdate C2CLocalCore
    C2CLocalArm C2CLocalSwitch C2CLocalStmt C2CLocalAlloc C2CLocalNames C2CPrototype
    C2CCallMemory C2CCallExpr C2CCallEffect C2CCallNames C2CCallConvert C2CCallAction
    C2CCallStmt C2CCallSwitch C2CCallLoop C2CCallFrame C2CScalarExpr C2CScalarOrder
    C2CScalarMemory C2CScalarTree C2CScalarConvert C2CScalarDen C2CScalarFrame
    C2CObjectImage C2CObjectCells C2CObjectSlot C2CObjectPoke C2CObjectUpdate C2CObjectRerun C2CObjectExpr C2CObjectContext C2CObjectMemory
    C2CObjectOrder C2CObjectTree C2CObjectReach C2CObjectMove C2CObjectWorld C2CObjectDen
    C2CObjectValue C2CObjectStmt C2CObjectJump C2CObjectUnitTree C2CObjectFrame
    C2CObjectFunction C2CObjectUnit C2CObjectProgram C2CObjectQuiet C2CTrace
    C2CObjectWiden C2CObjectImports C2CObjectCalm C2CObjectPlus C2CObjectPrune C2CObjectDrop C2CObjectResult""".split()
IMPORTS |= {f"LCC.Cparser.{m}": f"import LCC.AArch64.Cparser.{m}" for m in TYPED}
IMPORTS |= {f"LCC.Cfrontend.{m}": f"import LCC.AArch64.Cfrontend.{m}" for m in C2C_PROOFS}
IMPORTS["LCC.Cfrontend.SimplLocalsproof"] = "import LCC.AArch64.SimplLocalsproof"
IMPORTS["LCC.Driver.FrontendHook"] = "import LCC.AArch64.FrontendHook"


# Lemmas about memory in ObjectLocal, ObjectMoves, ObjectReading and ObjectTwin, copied with the modules.
COPIED_MEM = {"Agree", "Put", "Frame", "Rest", "Same", "Dead", "Matches", "mask", "put", "puts", "Hit", "Held", "Beside", "Kept", "Wrote"}


def open_mem(m):
    """`open Mem (..)` for names of the shared Mem and of its copied part."""
    names = m.group(1).split()
    parts = [("LCC.Mem", [n for n in names if n not in COPIED_MEM]),
             ("LCC.AArch64.Mem", [n for n in names if n in COPIED_MEM])]
    return "\n".join(f"open {space} ({' '.join(part)})" for space, part in parts if part)


def goto_target(m):
    """The Target of a jump, next to LCC.Target in the scope of the copies."""
    line = m.group()
    if line.startswith("open "):
        return line
    return re.sub(r"(?<![\w.])Target\b", "Cparser.CSemantics.Scalars.Target", line)


def source_proof(source, **more):
    spec = cparser(source, f"LCC/{source}.lean", nested=True, **more)
    if "Object" in source:
        spec["regexes"] = [*spec["regexes"], (r"(?m)^.*(?<![\w.])Target\b.*$", goto_target)]
    spec["regexes"] = [*SHARED_ARCHI, *spec["regexes"],
                       (r"\b_root_\.LCC\.(?=Cparser|Cfrontend)", "_root_.LCC.AArch64."),
                       # The passes of x86-64 are in scope with the shared parser.
                       (rf"(?<![\w.])({'|'.join(CPARSER)})\.(?=[a-z_])", r"AArch64.Cparser.\1."),
                       (r"\bDriver\.FrontendHook\b", "FrontendHook"),
                       (r"(?m)^open Ctypes \(", "open LCC.Ctypes ("),
                       (r"(?m)^open Mem \(([^()]*)\)$", open_mem),
                       (r"\bfrom LCC\.AArch64\.Cfrontend\.C2C\b", "from LCC.AArch64.C2C"),
                       # Shared parts of the typed semantics.
                       (r"(?m)^open Cparser\.CSemantics\.(?!Scalars|Objects)", "open LCC.Cparser.CSemantics."),
                       (r"\bfrom LCC\.Cfrontend\.(?=C2C\w)", "from LCC.AArch64.Cfrontend."),
                       (r"\bfrom LCC\.Cparser\.", "from LCC.AArch64.Cparser.")]
    # With these, names and `open` also find the shared namespaces that the
    # source is in.
    folder, module = source.rsplit("/", 1)
    around, exists = "", ""
    if folder == "Cparser":
        around = " LCC.Cparser LCC.Cparser.CSemantics"
    if module.startswith("Elab"):
        around = " LCC.Cparser LCC.Cparser.ElabProof"
        exists = """
namespace LCC.Cparser.ElabProof
end LCC.Cparser.ElabProof
namespace LCC.AArch64.Cparser
export LCC.Cparser (loc)
end LCC.AArch64.Cparser
"""
    if folder == "Driver/Integration":  # Language is also a name of Mathlib
        spec["regexes"] += [(r"(?<![\w.])Language\b", "LCC.Integration.Source.Language")]
        if module != "Capture":
            around = " LCC.Integration.Source"
    spec["prelude"] = f"""{exists}
open LCC{around}
variable [abi : LCC.AArch64.ABI]
set_option linter.unusedSectionVars false
"""
    return spec


MODULES |= {f"Cparser/{m}": source_proof(f"Cparser/{m}") for m in TYPED}
MODULES |= {f"Cfrontend/{m}": source_proof(f"Cfrontend/{m}") for m in C2C_PROOFS}
# The runs of the driver's front end. Its options are those of FrontendHook.
IMPORTS["LCC.Driver.FrontendHookProof"] = "import LCC.AArch64.FrontendHookProof"
MODULES["FrontendHookProof"] = source_proof("Driver/FrontendHookProof")
MODULES["Integration/Capture"] = source_proof("Driver/Integration/Capture", edits=[
    ("import LCC.Driver.Integration.Expanded\n", ""),
    ("def frontend (opts : Pipeline.Options) : Options :=\n"
     "  { flags := opts.flags, diagnostics := opts.diagnostics }\n\n", ""),
    ("(frontend opts)", "opts", None), ("Pipeline.Options", "Options", None)])
IMPORTS["LCC.Driver.Integration.Capture"] = "import LCC.AArch64.Integration.Capture"
IMPORTS["LCC.Driver.Integration.ObjectTyped"] = "import LCC.AArch64.Integration.ObjectTyped"
IMPORTS["LCC.Driver.Integration.ObjectResults"] = "import LCC.AArch64.Integration.ObjectResults"
MODULES["Integration/ObjectResults"] = source_proof("Driver/Integration/ObjectResults", edits=[
    ("import LCC.AArch64.Integration.ObjectTyped\n",
     "import LCC.Driver.Integration.SourceLanguage\nimport LCC.AArch64.Integration.ObjectTyped\n"),
    ("open Cparser FrontendHook Diagnostics\n", "open Cparser FrontendHook LCC.Cparser.Diagnostics\n"),
    ("Pipeline.Options", "FrontendHook.Options", None)])
MODULES["Integration/ObjectLanguage"] = source_proof("Driver/Integration/ObjectLanguage")
MODULES["Integration/SourceInput"] = source_proof("Driver/Integration/SourceInput", edits=[
    ("Pipeline.Options", "FrontendHook.Options", None)])
# The imports for calls like `printf("%d", x)`. The compiler with them is in
# Integration/ObjectCalls.lean.
MODULES["Integration/ObjectWide"] = source_proof("Driver/Integration/ObjectWide", edits=[
    ("import LCC.X86.AsmexpandProof.OpenCheck\n", ""),
    ("    exact hn.1.1.2\n", "    exact hn.1.2\n"),
    ("deriving instance DecidableEq for Asm.Function\n", ""),
    ("deriving instance DecidableEq for Program\n", ""),
    ("deriving instance DecidableEq for Fundef\n", ""),
    ("deriving instance DecidableEq for Globvar\n", ""),
    ("deriving instance DecidableEq for Globdef\n", ""),
    ("Asm.instruction", "Asm.Instruction", None), ("Asm.program", "Asm.Program", None),
    (".Pcall_s", ".Pbl", None), (".Pjmp_s", ".Pbs", None)],
    cut=[("variable {opts : Pipeline.Options}", "/-! ## Models that do not look"),
         ("/-! ## After the expansion -/", "end LCC.Integration")])
# The termination proofs apply these lemmas without the ABI.
MODULES["Cfrontend/C2CStmt"]["edits"] = [
    (f"private theorem {name}_size", f"omit abi in\nprivate theorem {name}_size")
    for name in ("default", "case", "sequence", "switch")]
for module in ("Cparser/ObjectLocal", "Cparser/ObjectMoves", "Cparser/ObjectReading", "Cparser/ObjectTempFrame",
               "Cparser/ObjectTwin", "Cfrontend/C2CObjectPrune"):
    MODULES[module]["edits"] = [
        ("\nnamespace LCC.AArch64.Mem\n", "\nnamespace LCC.AArch64.Mem\nopen LCC.Mem\n")]
# A lemma's memory, defined in the namespace of the shared `Mem`.
MODULES["Cparser/ObjectReading"]["edits"] += [
    ("def _root_.LCC.Mem.padded ", "def padded "), ("m₁.padded m₂.nextblock", "padded m₁ m₂.nextblock")]
MODULES["Cparser/ObjectMove"]["edits"] = [("\nnamespace Mem\n", "\nnamespace Mem\nopen LCC.Mem\n")]
MODULES["Cfrontend/C2CObjectReach"]["edits"] = [("_root_.LCC.Mem.Rest.past", "_root_.LCC.AArch64.Mem.Rest.past")]
# This target has no builtin functions of its own with a semantics.
MODULES["Cparser/ObjectBuiltin"]["edits"] = [
    (f"(.BI_standard .{name})", f".{name}") for name in ("BI_fabs", "BI_fabsf", "BI_fsqrt")] + [
    (".Vfloat x.sqrt", ".Vfloat (FP64.sqrt x)"), (".Vsingle x.sqrt", ".Vsingle (FP32.sqrt x)")]
MODULES["Cfrontend/C2CObjectValue"]["edits"] = [
    (" ||\n    (platform_builtin_table.map (·.1)).contains name", "")]
MODULES["Cfrontend/C2CObjectFunction"]["edits"] = [
    ("some (.BI_standard .BI_fabs)", "some .BI_fabs"),
    ("LCC.Cfrontend.C2CProof.Objects.allocating_iff", "LCC.AArch64.Cfrontend.C2CProof.Objects.allocating_iff", None),
    ("""  split at h
  · rename_i b hb
    simp only [look _ _ _ hb, Bool.or_true, Bool.true_or]
  · split at h
    · rename_i b hb
      simp only [look _ _ _ hb, Bool.or_true]
    · cases h
""", "  simp only [look _ _ _ h, Bool.or_true]\n")]
# The type of plain char depends on the ABI.
MODULES["Cfrontend/C2CScalarMemory"]["edits"] = [
    ("  cases k <;> exact ⟨_, rfl, rfl, fun _ => rfl⟩\n",
     "  cases abi with\n  | mk a => cases a <;> cases k <;> exact ⟨_, rfl, rfl, fun _ => rfl⟩\n")]
# An import for a call like `printf("%d", x)` has a parameter for each argument.
# Apple passes the ones that the function does not declare on the stack, so
# the convention of the import has the declared number.
MODULES["Cparser/ObjectTypes"]["edits"] = [
    ("""/-- Hints for the compiler, which have no meaning, and the mark above. Some are
    promises about the function. They take no behavior from a program. -/
def hint : C.attribute' → Bool
""", """/-- The name has a space, so that no source has this attribute. The imports
    of C2CObjectImports record in it how many parameters the function declares. -/
def fixedMark : String := "fixed parameters"

def fixedParams (n : Nat) : C.attributes → Nat
  | .Attr s [.AInt i] :: a => if s == fixedMark then i.toNat else fixedParams n a
  | _ :: a => fixedParams n a
  | [] => n

/-- Hints for the compiler, which have no meaning, and the marks above. Some are
    promises about the function. They take no behavior from a program. -/
def hint : C.attribute' → Bool
"""),
    ('s == "__structreturn" || [', 's == "__structreturn" || s == fixedMark || ['),
    ("cc_vararg := some ps.length", "cc_vararg := some (fixedParams ps.length a)")]
MODULES["Cfrontend/C2CObjectImports"]["edits"] = [
    ("""  let t' : C.typ := .TFun r (some (ps ++ more.map ((⟨"", 0⟩, ·)))) true a
""", """  let t' : C.typ := .TFun r (some (ps ++ more.map ((⟨"", 0⟩, ·)))) true
    (.Attr fixedMark [.AInt ps.length] :: a)
""")]
MODULES["Cfrontend/C2CObjectUnit"]["edits"] = [
    ("\nnamespace LCC.AArch64.Csyntax\n", "\nnamespace LCC.AArch64.Csyntax\nopen LCC.Csyntax\n")]
# A termination proof uses this lemma without the ABI.
MODULES["Cparser/ElabObjectTypes"]["edits"] = [
    ("theorem chosen_size", "omit abi in\ntheorem chosen_size")]
MODULES["Cparser/ObjectConsole"]["edits"] = [("open LCC.Interp (", "open LCC.AArch64.Interp (")]

# The printers behind -dclight, -drtl, -dltl and -dmach. They are not
# verified. Cminor has the syntax of the source, whose printer serves as it
# is. The names of the registers are beside the target's PrintOp.
IMPORTS["LCC.X86.PrintOp"] = "import LCC.AArch64.PrintOp"
IMPORTS["LCC.Backend.Mach"] = "import LCC.AArch64.Mach"
NO_MACHINE = ("import LCC.AArch64.Cparser.Machine\n", "")
MODULES |= {
    "PrintClight": FRONT | {
        "cut": [("/-! Focused guards for per-global literal classification. -/", "end PrintClight\n")]},
    "PrintRTL": {
        "prelude": "\n",
        "cut": [("/-! Focused guards for the atom resolver threaded through RTL instructions. -/",
                 "end PrintRTL\n")]},
    "PrintLTL": {
        "prelude": "\n",
        "cut": [("/-! ## Executable parity guards -/", "end PrintLTL\n")],
        "regexes": [(r"LCC\.(mreg|slot|loc)\b", r"\1")],
        "edits": [NO_MACHINE]},
    "PrintMach": {
        "prelude": "\n",
        "cut": [("/-! ## Executable parity guards -/", "end PrintMach\n")],
        "regexes": [(r"\bmreg\b", "Mreg")],
        "edits": [NO_MACHINE]},
}
