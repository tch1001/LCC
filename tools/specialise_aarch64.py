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
        Linearize Tunneling""".split()
}
# Here LTL depends on Linear rather than the reverse, and re-exports the
# operator and external-call lemmas.
IMPORTS["LCC.Backend.Linear"] = "import LCC.AArch64.LTL"

REGEXES = [
    # The ABI selects the argument locations.
    (r"(?<![\w.])loc_arguments (?=[(\w])", "loc_arguments abi.kind "),
]

MODULES = {
    # Corollaries of external_call_spec for the target's builtin semantics.
    "ExternalCalls": {
        "source": "LCC/Common/Events.lean",
        "imports": ["LCC.AArch64.Conventions", "LCC.AArch64.Events"],
        "keep": ["external_call_" + s for s in
                 """well_typed_gen symbols_preserved valid_block max_perm readonly
                    mem_extends mem_inject_gen trace_length receptive determ
                    well_typed nextblock mem_inject match_traces
                    deterministic""".split()],
    },
    # LCC.AArch64.Linear already holds the location-set functions of LTL.v.
    "LTL": {
        "drop": ["locset", "call_regs", "return_regs", "undef_caller_save_regs",
                 "reglist", "undef_regs", "destroyed_by_getstack"],
        "edits": [("import LCC.AArch64.Conventions",
                   "import LCC.AArch64.Linear\nimport LCC.AArch64.OpCompat\n"
                   "import LCC.AArch64.ExternalCalls")],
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
}
