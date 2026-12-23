"""AArch64 parameters for tools/specialise.py."""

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
        RTLgenspec Cminortyping Selection""".split()
}
IMPORTS["LCC.X86.Machregs"] = "import LCC.AArch64.Machregs"
IMPORTS["LCC.X86.Conventions1"] = "import LCC.AArch64.Conventions"
IMPORTS |= {f"LCC.Cfrontend.{m}": f"import LCC.AArch64.{m}"
            for m in """Cop Csem Cstrategy Ctyping Clight Csharpminor SimplExpr SimplExprspec
                SimplLocals Cshmgen Cminorgen""".split()}
IMPORTS |= {f"LCC.X86.{m}": f"import LCC.AArch64.{m}"
            for m in """SelectOp SelectLong SelectDiv SplitLong SelectOpproof SplitLongproof
                SelectLongproof SelectDivproof""".split()}
IMPORTS["LCC.X86.Archi"] = "import LCC.AArch64.Archi"
IMPORTS["LCC.X86.SelectLong"] += "\nimport LCC.AArch64.SplitLong"
IMPORTS["LCC.X86.Op"] = "import LCC.AArch64.OpCompat\nimport LCC.AArch64.ExternalCalls"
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
FRONT = {"dir": "LCC/Cfrontend", "prelude": "\n",
         "regexes": [(r"(?<![\w.])Archi\.", "LCC.Archi.")]}


def float_operations(args, count):
    """Edits that select the target's NaN results in the operations of Cop.v."""
    return [(f"({source}.{op} {args})", f"({new}.{op} {args})", count)
            for source, new in (("Float", "FP64"), ("Float32'", "FP32"))
            for op in ("add", "sub", "mul", "div")]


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
            ("import LCC.Common.Builtins\n", "import LCC.AArch64.Builtins\n"),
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
}
