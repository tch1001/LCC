#!/usr/bin/env python3
"""Translate CompCert's menhir-generated `cparser/Parser.v` into Lean 4.

The input is machine-generated Coq: a `token` inductive, the `Gram` module
(terminals, nonterminals, semantic types, productions and their semantic
actions) and the `Aut` module (the LR(1) automaton tables).  Everything is
highly regular, so a line/regex oriented reader is enough — no general Coq
parser is needed.

Output: `LCC/Cparser/Parser_tables1..7.lean` (the tables) and
`LCC/Cparser/Parser.lean` (the `Grammar`/`Automaton` instances, the two
kernel-checked validator theorems and the `translation_unit_file` entry
point).

Mapping decisions
-----------------
* Coq `positive`/`N` literals become Lean `Nat` (MenhirLib's `Numbered`
  was ported with a `Nat` injection and an *exclusive* bound, so indices
  are shifted from Coq's 1-based numbering to 0-based).
* `Numbered.surj` is emitted as a balanced `if n < k then _ else _` tree
  rather than a `match` on `Nat` literals: `Nat.decLt` is GMP-accelerated
  in the kernel, whereas a literal `match` would unfold unary.
* Coq's `A * B * C` is *left* nested (`(A * B) * C`) while Lean's `×` is
  right nested, so products and tuples are re-parenthesized explicitly.
* Constructors of `Cabs` live in the namespace of their inductive in Lean
  (`Cabs.BINARY` -> `expression.BINARY`); the map is read out of
  `LCC/Cparser/Cabs.lean` so that divergences (`attribute` -> `attribute'`)
  are picked up automatically.
* The per-state rows of `action_table`, `goto_table` and `items_of_state`
  become individual top-level definitions, so the dispatching `match` stays
  small and the kernel never has to carry the whole table around.

Usage: python3 tools/translate_parser.py [--src cparser/Parser.v] [--out LCC/Cparser]
"""

from __future__ import annotations

import argparse
import os
import re
import sys
from typing import Dict, List, Tuple

SAFE_PARTS = [
    "is_shift_head_symbs",
    "is_goto_head_symbs",
    "is_shift_past_state",
    "is_goto_past_state",
    "is_reduce_ok",
]

# Number of state-range chunks for `is_non_terminal_closed` (see emitter).
NTC_CHUNKS = 16

SAFE_CHUNKS = 16
SAFE_CHUNK_BODIES = {
    "is_shift_past_state": "shiftPastStateBody",
    "is_goto_past_state": "gotoPastStateBody",
    "is_reduce_ok": "reduceOkBody",
}

COMPLETE_PARTS = [
    ("is_nullable_stable", False),
    ("is_first_stable", False),
    ("is_start_future", True),
    ("is_terminal_shift", True),
    ("is_end_reduce", True),
    ("is_non_terminal_goto", True),
    ("is_start_goto", False),
    ("is_non_terminal_closed", True),
]

HEADER = """/-
  LCC — Lean C Compiler
  GENERATED FILE — DO NOT EDIT.
  Regenerate with `tools/translate_parser.py` (translates the
  menhir-generated `cparser/Parser.v` of CompCert).

  {what}
-/
"""


# --------------------------------------------------------------------------
# Reading Cabs.lean: constructor -> inductive, and type names
# --------------------------------------------------------------------------


def read_cabs(path: str) -> Dict[str, str]:
    """Map a Coq `Cabs.X` name to the corresponding Lean name."""
    lines = open(path).read().split("\n")
    result: Dict[str, str] = {}
    types: List[str] = []
    current = None
    for raw in lines:
        line = raw.rstrip()
        stripped = line.strip()
        if stripped.startswith("--") or stripped.startswith("/-") or stripped.startswith("-/"):
            continue
        m = re.match(r"(?:@\[[^\]]*\]\s*)?(inductive|structure|abbrev|def)\s+([A-Za-z_][A-Za-z0-9_']*)", stripped)
        if m:
            kind, name = m.group(1), m.group(2)
            types.append(name)
            current = name if kind in ("inductive",) else None
            continue
        if stripped.startswith("end") or stripped.startswith("namespace") or stripped.startswith("deriving"):
            if stripped.startswith("end") or stripped.startswith("namespace"):
                current = None
            continue
        if current is not None and stripped.startswith("|"):
            # `| A | B | C` or `| Ctor (x : T) ...`
            for part in stripped.split("|"):
                part = part.strip()
                if not part:
                    continue
                cm = re.match(r"([A-Za-z_][A-Za-z0-9_']*)", part)
                if cm:
                    ctor = cm.group(1)
                    if ctor in result:
                        raise SystemExit(f"duplicate Cabs constructor {ctor}")
                    result[ctor] = f"{current}.{ctor}"
    for t in types:
        if t not in result:
            result[t] = t
    # Coq name -> Lean name for the renamed pieces.
    result["attribute"] = "attribute'"
    return result


# --------------------------------------------------------------------------
# Tokenizer / structural renderer for Coq terms and types
# --------------------------------------------------------------------------

TOKEN_RE = re.compile(
    r"""
      (?P<comment>\(\*.*?\*\))
    | (?P<ws>\s+)
    | (?P<pct>%[A-Za-z_]+)
    | (?P<arrow>->)
    | (?P<darrow>=>)
    | (?P<assign>:=)
    | (?P<cons>::)
    | (?P<open>[\(\[])
    | (?P<close>[\)\]])
    | (?P<punct>[,;|'*])
    | (?P<ident>[A-Za-z_][A-Za-z0-9_.']*)
    """,
    re.VERBOSE | re.DOTALL,
)


class Group:
    __slots__ = ("kind", "items")

    def __init__(self, kind: str, items: list):
        self.kind = kind  # "(" or "["
        self.items = items

    def __repr__(self):  # pragma: no cover - debugging aid
        return f"Group({self.kind}, {self.items!r})"


def tokenize(text: str) -> list:
    """Tokenize and build the bracket tree."""
    pos = 0
    stack: List[Tuple[str, list]] = [("", [])]
    n = len(text)
    while pos < n:
        m = TOKEN_RE.match(text, pos)
        if m is None:
            raise SystemExit(f"cannot tokenize at {text[pos:pos+60]!r}")
        pos = m.end()
        kind = m.lastgroup
        val = m.group()
        if kind in ("comment", "ws", "pct"):
            continue
        if kind == "open":
            stack.append((val, []))
        elif kind == "close":
            if len(stack) == 1:
                raise SystemExit(f"unbalanced {val} in {text!r}")
            k, items = stack.pop()
            expect = ")" if k == "(" else "]"
            if val != expect:
                raise SystemExit(f"mismatched bracket in {text!r}")
            stack[-1][1].append(Group(k, items))
        else:
            stack[-1][1].append(val)
    if len(stack) != 1:
        raise SystemExit(f"unbalanced parentheses in {text!r}")
    return stack[0][1]


def split_top(items: list, sep: str) -> List[list]:
    out: List[list] = [[]]
    for it in items:
        if isinstance(it, str) and it == sep:
            out.append([])
        else:
            out[-1].append(it)
    return out


def nest_left(parts: List[str]) -> str:
    """Coq tuples/products are left-nested; Lean's are right-nested."""
    acc = parts[0]
    for p in parts[1:]:
        acc = f"({acc}, {p})"
    return acc


def nest_left_ty(parts: List[str]) -> str:
    acc = parts[0]
    for p in parts[1:]:
        acc = f"({acc} × {p})"
    return acc


# --- terms ----------------------------------------------------------------

TERM_IDENTS = {
    "fst": "Prod.fst",
    "snd": "Prod.snd",
    "rev": "List.reverse",
    "rev'": "List.reverse",
    "List.rev": "List.reverse",
    "List.rev'": "List.reverse",
    "List.app": "List.append",
    "app": "List.append",
    "Some": "some",
    "None": "none",
    "nil": "[]",
    "true": "true",
    "false": "false",
}


# Lean 4 keywords that occur as menhir-chosen semantic-action binders.
LEAN_KEYWORDS = {
    "def", "end", "in", "at", "by", "do", "else", "from", "fun", "have",
    "if", "let", "match", "open", "show", "then", "this", "where", "with",
    "theorem", "instance", "class", "structure", "inductive", "abbrev",
    "example", "section", "namespace", "variable", "mutual", "deriving",
    "Type", "Prop", "Sort", "forall", "exists",
}


class Renderer:
    def __init__(self, cabs: Dict[str, str]):
        self.cabs = cabs
        # Bare identifiers that a semantic action must not bind, because the
        # generated code uses them as namespaces (`name.Name`, …) or because
        # Lean reserves them.  Menhir does pick e.g. `name`, `loc`, `def`.
        self.reserved = LEAN_KEYWORDS | {v.split(".")[0] for v in cabs.values()}

    def ident(self, name: str, rename: bool = True) -> str:
        if name.startswith("Cabs."):
            base = name[len("Cabs."):]
            if base not in self.cabs:
                raise SystemExit(f"unknown Cabs name: {name}")
            return self.cabs[base]
        if name in TERM_IDENTS:
            return TERM_IDENTS[name]
        if rename and name in self.reserved:
            return name + "_"
        return name

    # -- expressions/patterns ---------------------------------------------

    def term(self, items: list) -> str:
        """Render a token sequence as a Lean term (or pattern)."""
        if not items:
            return "()"
        head = items[0]
        if isinstance(head, str) and head == "let":
            return self.let_term(items)
        if isinstance(head, str) and head == "match":
            return self.match_term(items)
        if isinstance(head, str) and head == "fun":
            idx = index_of(items, "=>")
            args = " ".join(self.atom(a) for a in items[1:idx])
            body = self.term(items[idx + 1:])
            return f"fun {args} => {body}" if args else f"fun _u => {body}"
        return " ".join(self.atom(a) for a in items)

    def let_term(self, items: list) -> str:
        # let ' PAT := EXPR in BODY   ->   match EXPR with | PAT => BODY
        i = 1
        if isinstance(items[i], str) and items[i] == "'":
            i += 1
        j = index_of(items, ":=", i)
        pat = self.term(items[i:j])
        k = index_of(items, "in", j)
        expr = self.term(items[j + 1:k])
        body = self.term(items[k + 1:])
        return f"match {expr} with | {pat} => {body}"

    def match_term(self, items: list) -> str:
        i = index_of(items, "with")
        expr = self.term(items[1:i])
        rest = items[i + 1:]
        if rest and isinstance(rest[-1], str) and rest[-1] == "end":
            rest = rest[:-1]
        j = index_of(rest, "=>")
        pat = self.term(rest[:j])
        body = self.term(rest[j + 1:])
        return f"match {expr} with | {pat} => {body}"

    def atom(self, item) -> str:
        if isinstance(item, str):
            if item == "::":
                return "::"
            return self.ident(item)
        if item.kind == "(":
            parts = split_top(item.items, ",")
            if len(parts) == 1:
                if not parts[0]:
                    return "()"
                return f"({self.term(parts[0])})"
            return nest_left([self.term(p) for p in parts])
        # list literal
        parts = split_top(item.items, ";")
        if len(parts) == 1 and not parts[0]:
            return "[]"
        return "[" + ", ".join(self.term(p) for p in parts) + "]"

    # -- types -------------------------------------------------------------

    def type(self, items: list) -> str:
        parts = split_top(items, "*")
        if len(parts) > 1:
            return nest_left_ty([self.type(p) for p in parts])
        idx = index_of_opt(items, "->")
        if idx is not None:
            return f"{self.type(items[:idx])} → {self.type(items[idx + 1:])}"
        return " ".join(self.type_atom(a) for a in items)

    def type_atom(self, item) -> str:
        if isinstance(item, str):
            if item == "list":
                return "List"
            if item == "option":
                return "Option"
            if item == "bool":
                return "Bool"
            if item == "unit":
                return "Unit"
            if item == "nat":
                return "Nat"
            return self.ident(item, rename=False)
        if item.kind == "(":
            if not item.items:
                return "Unit"
            return f"({self.type(item.items)})"
        raise SystemExit("unexpected list literal in a type")

    def type_str(self, text: str) -> str:
        return self.type(tokenize(text))

    def term_str(self, text: str) -> str:
        return self.term(tokenize(text))


def index_of(items: list, tok: str, start: int = 0) -> int:
    for i in range(start, len(items)):
        if isinstance(items[i], str) and items[i] == tok:
            return i
    raise SystemExit(f"token {tok!r} not found in {items!r}")


def index_of_opt(items: list, tok: str):
    for i, it in enumerate(items):
        if isinstance(it, str) and it == tok:
            return i
    return None


# --------------------------------------------------------------------------
# Reading Parser.v
# --------------------------------------------------------------------------

TOPLEVEL_RE = re.compile(
    r"^(Definition|Inductive|Global|Include|Module|End|Extract|Theorem|Local|Unset|Set|From|Require|Import|Proof)\b"
)


class Source:
    def __init__(self, path: str):
        self.lines = open(path).read().split("\n")
        self.starts: List[int] = [i for i, l in enumerate(self.lines) if TOPLEVEL_RE.match(l)]

    def section(self, pattern: str) -> Tuple[int, List[str]]:
        """Return (start line index, lines) of the first top-level statement
        whose first line matches `pattern`."""
        rx = re.compile(pattern)
        for k, i in enumerate(self.starts):
            if rx.match(self.lines[i]):
                end = self.starts[k + 1] if k + 1 < len(self.starts) else len(self.lines)
                return i, self.lines[i:end]
        raise SystemExit(f"section not found: {pattern}")

    def sections(self, pattern: str):
        rx = re.compile(pattern)
        for k, i in enumerate(self.starts):
            m = rx.match(self.lines[i])
            if m:
                end = self.starts[k + 1] if k + 1 < len(self.starts) else len(self.lines)
                yield m, self.lines[i:end]


def match_arms(lines: List[str]) -> List[Tuple[str, str]]:
    """Parse the `| pat => rhs` arms of a one-line-per-arm Coq match."""
    body = "\n".join(lines)
    body = body[body.index("match"):]
    out = []
    for m in re.finditer(r"^\s*\|\s*(.*?)\s*=>\s*(.*)$", body, re.MULTILINE):
        out.append((m.group(1), m.group(2).rstrip()))
    # drop a trailing "end." artefact if it ended up glued to the last rhs
    if out:
        last_pat, last_rhs = out[-1]
        out[-1] = (last_pat, re.sub(r"\s*end\.\s*$", "", last_rhs))
    return out


def strip_list(rhs: str) -> str:
    return re.sub(r"%list\s*$", "", rhs.strip()).rstrip(".").strip()


# --------------------------------------------------------------------------
# Numbered instances
# --------------------------------------------------------------------------


def parse_inductive(lines: List[str]) -> List[str]:
    ctors = []
    for l in lines[1:]:
        m = re.match(r"^\|\s*([A-Za-z_][A-Za-z0-9_']*)\s*\.?\s*$", l.strip())
        if m:
            ctors.append(m.group(1))
    return ctors


def parse_inj(lines: List[str]) -> Dict[str, int]:
    out = {}
    for l in lines:
        m = re.match(r"^\s*\|\s*([A-Za-z_][A-Za-z0-9_.']*)\s*=>\s*(\d+)%positive\s*$", l)
        if m:
            out[m.group(1)] = int(m.group(2))
    return out


def surj_tree(ctors: List[str], lo: int, hi: int, indent: str) -> str:
    if hi - lo == 1:
        return f".{ctors[lo]}"
    mid = (lo + hi) // 2
    a = surj_tree(ctors, lo, mid, indent)
    b = surj_tree(ctors, mid, hi, indent)
    return f"if n < {mid} then {a} else {b}"


def emit_numbered(tyname: str, ctors: List[str], order: Dict[str, int]) -> str:
    """`inductive`, `Numbered` and `Alphabet` for one alphabet."""
    ordered = sorted(ctors, key=lambda c: order[c])
    idx = {c: i for i, c in enumerate(ordered)}
    n = len(ordered)
    out = []
    out.append(f"/-- Coq `{tyname}'` (menhir-generated). -/")
    out.append(f"inductive {tyname}' : Type where")
    for c in ctors:
        out.append(f"  | {c}")
    out.append("")
    out.append(f"/-- Coq `{tyname}`. -/")
    out.append(f"abbrev {tyname} := {tyname}'")
    out.append("")
    out.append(f"/-- Coq `{tyname}Num.inj` (0-based: Lean's `Numbered` bound is exclusive). -/")
    out.append(f"def {tyname}Inj : {tyname} → Nat")
    for c in ctors:
        out.append(f"  | .{c} => {idx[c]}")
    out.append("")
    out.append(f"/-- Coq `{tyname}Num.surj`, as a balanced search tree over `Nat`")
    out.append("    (kernel-friendly: `Nat.decLt` is GMP-accelerated). -/")
    out.append(f"def {tyname}Surj (n : Nat) : {tyname} :=")
    out.append("  " + surj_tree(ordered, 0, n, "  "))
    out.append("")
    out.append(f"/-- Coq `{tyname}Num`. -/")
    out.append(f"instance {tyname}Num : Numbered {tyname} where")
    out.append(f"  inj := {tyname}Inj")
    out.append(f"  surj := {tyname}Surj")
    out.append(f"  surj_inj_compat x := by cases x <;> rfl")
    out.append(f"  inj_bound := {n}")
    out.append(f"  inj_bound_spec x := by cases x <;> decide")
    out.append("")
    out.append(f"/-- Coq `{tyname[0].upper() + tyname[1:]}Alph`. -/")
    out.append(f"instance {tyname}Alph : Alphabet {tyname} := NumberedAlphabet")
    out.append("")
    return "\n".join(out)


# --------------------------------------------------------------------------
# Balanced `Nat` search trees (used for every `noninitstate`-keyed table)
# --------------------------------------------------------------------------


def if_tree(leaves: List[str], var: str, indent: str, lo: int = 0, hi: int = -1) -> str:
    """`if n < mid then … else …` over contiguous 0-based indices.

    A `match` on a 664-constructor inductive costs the kernel one pass over
    the whole 664-argument `casesOn` spine per lookup; this costs ~log2(664)
    GMP-accelerated `Nat.decLt` steps instead, which is what makes the
    validators reduce in minutes rather than hours.
    """
    if hi < 0:
        hi = len(leaves)
    if hi - lo == 1:
        return leaves[lo]
    mid = (lo + hi) // 2
    a = if_tree(leaves, var, indent + "  ", lo, mid)
    b = if_tree(leaves, var, indent + "  ", mid, hi)
    return (f"if {var} < {mid} then\n{indent}  {a}\n{indent}else\n{indent}  {b}")


def emit_fin_alphabet(buf: List[str], tyname: str, n: int, mk: str) -> None:
    """`Fin n` as an alphabet: `Numbered` is the identity on `Fin.val`."""
    buf.append(f"/-- Coq `{tyname}'`.  Represented as `Fin {n}` rather than as an")
    buf.append(f"    inductive with {n} constructors: every table keyed by it is then a")
    buf.append("    balanced `Nat` search tree and every comparison a machine `Nat`")
    buf.append("    comparison, which is what lets the validators reduce in the")
    buf.append("    kernel at this scale. -/")
    buf.append(f"abbrev {tyname} := Fin {n}")
    buf.append("")
    buf.append(f"/-- The `i`-th `{tyname}` (Coq's `Nis'k`, renumbered 0-based). -/")
    buf.append(f"def {mk} (i : Nat) : {tyname} := ⟨i % {n}, Nat.mod_lt i (by decide)⟩")
    buf.append("")
    buf.append(f"/-- Coq `{tyname}Num`. -/")
    buf.append(f"instance {tyname}Num : Numbered {tyname} where")
    buf.append("  inj := Fin.val")
    buf.append(f"  surj := {mk}")
    buf.append("  surj_inj_compat x := by")
    buf.append("    cases x with")
    buf.append(f"    | mk v h => simp [{mk}, Nat.mod_eq_of_lt h]")
    buf.append(f"  inj_bound := {n}")
    buf.append("  inj_bound_spec x := x.isLt")
    buf.append("")
    buf.append(f"/-- Coq `{tyname[0].upper() + tyname[1:]}Alph`. -/")
    buf.append(f"instance {tyname}Alph : Alphabet {tyname} := NumberedAlphabet")
    buf.append("")


# --------------------------------------------------------------------------
# Main translation
# --------------------------------------------------------------------------


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--src", default="../cparser/Parser.v")
    ap.add_argument("--out", default="LCC/Cparser")
    ap.add_argument("--cabs", default="LCC/Cparser/Cabs.lean")
    args = ap.parse_args()

    src = Source(args.src)
    cabs = read_cabs(args.cabs)
    R = Renderer(cabs)

    files: Dict[str, List[str]] = {}

    def new_file(name: str, what: str, imports: List[str]) -> List[str]:
        buf: List[str] = [HEADER.format(what=what)]
        for imp in imports:
            buf.append(f"import {imp}")
        buf.append("")
        buf.append("set_option linter.unusedVariables false")
        buf.append("")
        buf.append("namespace LCC.Cparser.Parser")
        buf.append("")
        buf.append("open LCC.MenhirLib")
        buf.append("")
        files[name] = buf
        return buf

    # ---------------------------------------------------------------- part 1
    f1 = new_file(
        "Parser_tables1",
        "Alphabets of the C grammar: tokens, terminals, nonterminals and\n"
        "  their semantic types (Coq: the first half of module `Gram`).",
        ["LCC.MenhirLib.Main", "LCC.Cparser.Cabs"],
    )

    # token inductive
    _, tok_lines = src.section(r"^Inductive token : Type :=")
    f1.append("/-- Coq `token`: the tokens produced by the lexer. -/")
    f1.append("inductive token : Type where")
    for l in tok_lines[1:]:
        m = re.match(r"^\|\s*([A-Za-z_][A-Za-z0-9_']*)\s*:\s*(.*?)\s*->\s*token\s*\.?\s*$", l.strip())
        if m:
            f1.append(f"  | {m.group(1)} (v : {R.type_str(m.group(2))})")
    f1.append("")

    # terminals
    _, term_ind = src.section(r"^Inductive terminal' : Set :=")
    terminals = parse_inductive(term_ind)
    _, term_num = src.section(r"^Global Program Instance terminalNum")
    f1.append(emit_numbered("terminal", terminals, parse_inj(term_num)))

    # nonterminals
    _, nt_ind = src.section(r"^Inductive nonterminal' : Set :=")
    nonterminals = parse_inductive(nt_ind)
    _, nt_num = src.section(r"^Global Program Instance nonterminalNum")
    f1.append(emit_numbered("nonterminal", nonterminals, parse_inj(nt_num)))

    f1.append("/-- Coq `Gram.symbol` (output of MenhirLib's `Symbol` functor). -/")
    f1.append("abbrev symbol := Symbol terminal nonterminal")
    f1.append("")

    # semantic types
    _, tst = src.section(r"^Definition terminal_semantic_type")
    f1.append("/-- Coq `terminal_semantic_type`. -/")
    f1.append("def terminal_semantic_type : terminal → Type")
    for pat, rhs in match_arms(tst):
        f1.append(f"  | .{pat} => {R.type_str(rhs.rstrip('.'))}")
    f1.append("")

    _, ntst = src.section(r"^Definition nonterminal_semantic_type")
    f1.append("/-- Coq `nonterminal_semantic_type`. -/")
    f1.append("def nonterminal_semantic_type : nonterminal → Type")
    for pat, rhs in match_arms(ntst):
        f1.append(f"  | .{pat} => {R.type_str(rhs.rstrip('.'))}")
    f1.append("")

    f1.append("/-- Coq `symbol_semantic_type`. -/")
    f1.append("def symbol_semantic_type : symbol → Type")
    f1.append("  | .T t => terminal_semantic_type t")
    f1.append("  | .NT nt => nonterminal_semantic_type nt")
    f1.append("")

    _, tt = src.section(r"^Definition token_term")
    f1.append("/-- Coq `token_term`. -/")
    f1.append("def token_term : token → terminal")
    for pat, rhs in match_arms(tt):
        f1.append(f"  | .{pat.split()[0]} _ => .{rhs.rstrip('.')}")
    f1.append("")

    _, ts = src.section(r"^Definition token_sem")
    f1.append("/-- Coq `token_sem`. -/")
    f1.append("def token_sem (tok : token) : symbol_semantic_type (.T (token_term tok)) :=")
    f1.append("  match tok with")
    for pat, rhs in match_arms(ts):
        f1.append(f"  | .{pat.split()[0]} x => x")
    f1.append("")

    # productions
    _, prod_ind = src.section(r"^Inductive production' : Set :=")
    productions = parse_inductive(prod_ind)
    _, prod_num = src.section(r"^Global Program Instance productionNum")
    f1.append(emit_numbered("production", productions, parse_inj(prod_num)))

    # ---------------------------------------------------------------- part 2
    f2 = new_file(
        "Parser_tables2",
        "The productions of the C grammar with their semantic actions\n"
        "  (Coq: `Gram.prod_contents`), and the `Grammar` instance.",
        ["LCC.Cparser.Parser_tables1"],
    )
    _, pc = src.section(r"^Definition prod_contents")
    emit_prod_contents(f2, R, pc)

    f2.append("/-- Coq `prod_lhs`. -/")
    f2.append("def prod_lhs (p : production) : nonterminal := (prod_contents p).1.1")
    f2.append("")
    f2.append("/-- Coq `prod_rhs_rev`. -/")
    f2.append("def prod_rhs_rev (p : production) : List symbol := (prod_contents p).1.2")
    f2.append("")
    f2.append("/-- Coq `prod_action`. -/")
    f2.append("def prod_action (p : production) :")
    f2.append("    arrows_right (symbol_semantic_type (.NT (prod_lhs p)))")
    f2.append("      ((prod_rhs_rev p).map symbol_semantic_type) :=")
    f2.append("  (prod_contents p).2")
    f2.append("")
    f2.append("/-- Coq module `Gram` as a MenhirLib `Grammar`.  Kept semireducible on")
    f2.append("    purpose: with `@[reducible]` the elaborator reduces `grammar.token`")
    f2.append("    away and MenhirLib's `HAppend (List G.token) (Buffer G)` instance is")
    f2.append("    then no longer found. -/")
    f2.append("def grammar : Grammar where")
    f2.append("  terminal := terminal")
    f2.append("  nonterminal := nonterminal")
    f2.append("  TerminalAlph := terminalAlph")
    f2.append("  NonTerminalAlph := nonterminalAlph")
    f2.append("  symbol_semantic_type := symbol_semantic_type")
    f2.append("  production := production")
    f2.append("  ProductionAlph := productionAlph")
    f2.append("  prod_lhs := prod_lhs")
    f2.append("  prod_rhs_rev := prod_rhs_rev")
    f2.append("  prod_action := prod_action")
    f2.append("  token := token")
    f2.append("  token_term := token_term")
    f2.append("  token_sem := token_sem")
    f2.append("")

    # ---------------------------------------------------------------- part 3
    f3 = new_file(
        "Parser_tables3",
        "States of the LR(1) automaton, `nullable_nterm`, `first_nterm`,\n"
        "  `last_symb_of_non_init_state` and `start_nt` (Coq: module `Aut`).",
        ["LCC.Cparser.Parser_tables2"],
    )

    _, nn = src.section(r"^Definition nullable_nterm")
    f3.append("/-- Coq `nullable_nterm`. -/")
    f3.append("def nullable_nterm : nonterminal → Bool")
    for pat, rhs in match_arms(nn):
        f3.append(f"  | .{pat} => {rhs.rstrip('.')}")
    f3.append("")

    _, fn = src.section(r"^Definition first_nterm")
    f3.append("/-- Coq `first_nterm`. -/")
    f3.append("def first_nterm : nonterminal → List terminal")
    for pat, rhs in match_arms(fn):
        f3.append(f"  | .{pat} => {dotted_list(strip_list(rhs))}")
    f3.append("")

    # non-initial states, as `Fin n`
    _, nis_ind = src.section(r"^Inductive noninitstate' : Set :=")
    noninit = parse_inductive(nis_ind)
    _, nis_num = src.section(r"^Global Program Instance noninitstateNum")
    nis_inj = parse_inj(nis_num)
    NIS = {name: nis_inj[name] - 1 for name in noninit}
    n_nis = len(noninit)
    assert sorted(NIS.values()) == list(range(n_nis)), "noninitstate indices not contiguous"
    emit_fin_alphabet(f3, "noninitstate", n_nis, "nis")

    _, init_ind = src.section(r"^Inductive initstate' : Set :=")
    initstates = parse_inductive(init_ind)
    _, init_num = src.section(r"^Global Program Instance initstateNum")
    f3.append(emit_numbered("initstate", initstates, parse_inj(init_num)))

    f3.append("/-- Coq `Aut.state` (output of MenhirLib's `Types` functor). -/")
    f3.append("abbrev state := State initstate noninitstate")
    f3.append("")

    _, ls = src.section(r"^Definition last_symb_of_non_init_state")
    leaves = table_leaves(ls, NIS, n_nis, lambda rhs: symbol_term(rhs.rstrip(".")))
    f3.append("/-- Coq `last_symb_of_non_init_state`, keyed by the state index. -/")
    f3.append("def last_symb_aux (n : Nat) : symbol :=")
    f3.append("  " + if_tree(leaves, "n", "  "))
    f3.append("")
    f3.append("/-- Coq `last_symb_of_non_init_state`. -/")
    f3.append("def last_symb_of_non_init_state (s : noninitstate) : symbol :=")
    f3.append("  last_symb_aux s.val")
    f3.append("")

    _, sn = src.section(r"^Definition start_nt")
    f3.append("/-- Coq `start_nt`. -/")
    f3.append("def start_nt : initstate → nonterminal")
    for pat, rhs in match_arms(sn):
        f3.append(f"  | .{pat} => .{rhs.rstrip('.')}")
    f3.append("")

    # ---------------------------------------------------------------- part 4
    f4 = new_file(
        "Parser_tables4",
        "The action table of the LR(1) automaton (Coq: `Aut.action_table`).\n"
        "  Each row that inspects the lookahead becomes its own definition.",
        ["LCC.Cparser.Parser_tables3"],
    )
    _, at = src.section(r"^Definition action_table")
    emit_action_table(f4, at, NIS, n_nis)

    # ---------------------------------------------------------------- part 5
    f5 = new_file(
        "Parser_tables5",
        "The goto table of the LR(1) automaton (Coq: `Aut.goto_table`),\n"
        "  one definition per source state.",
        ["LCC.Cparser.Parser_tables3"],
    )
    _, gt = src.section(r"^Definition goto_table")
    emit_goto_table(f5, gt, NIS, n_nis)

    # ---------------------------------------------------------------- part 6
    f6 = new_file(
        "Parser_tables6",
        "Stack invariants of the automaton: `past_symb_of_non_init_state`,\n"
        "  the `state_set_*` predicates and `past_state_of_non_init_state`.",
        ["LCC.Cparser.Parser_tables3"],
    )
    _, ps = src.section(r"^Definition past_symb_of_non_init_state")

    def symlist(rhs: str) -> str:
        inner = strip_list(rhs)[1:-1].strip()
        return "[" + ", ".join(symbol_term(x.strip()) for x in inner.split(";") if x.strip()) + "]"

    leaves = table_leaves(ps, NIS, n_nis, symlist)
    f6.append("/-- Coq `past_symb_of_non_init_state`, keyed by the state index. -/")
    f6.append("def past_symb_aux (n : Nat) : List symbol :=")
    f6.append("  " + if_tree(leaves, "n", "  "))
    f6.append("")
    f6.append("/-- Coq `past_symb_of_non_init_state`. -/")
    f6.append("def past_symb_of_non_init_state (s : noninitstate) : List symbol :=")
    f6.append("  past_symb_aux s.val")
    f6.append("")

    emit_state_sets(f6, src, NIS, n_nis)

    _, pst = src.section(r"^Definition past_state_of_non_init_state")

    def predlist(rhs: str) -> str:
        inner = strip_list(rhs)[1:-1].strip()
        return "[" + ", ".join(x.strip() for x in inner.split(";") if x.strip()) + "]"

    leaves = table_leaves(pst, NIS, n_nis, predlist)
    f6.append("/-- Coq `past_state_of_non_init_state`, keyed by the state index. -/")
    f6.append("def past_state_aux (n : Nat) : List (state → Bool) :=")
    f6.append("  " + if_tree(leaves, "n", "  "))
    f6.append("")
    f6.append("/-- Coq `past_state_of_non_init_state`. -/")
    f6.append("def past_state_of_non_init_state (s : noninitstate) : List (state → Bool) :=")
    f6.append("  past_state_aux s.val")
    f6.append("")

    # ---------------------------------------------------------------- part 7
    f7 = new_file(
        "Parser_tables7",
        "The LR(1) items of each state (Coq: `Aut.lookahead_set_*`,\n"
        "  `Aut.items_of_state_*` and `Aut.items_of_state`).",
        ["LCC.Cparser.Parser_tables3"],
    )
    emit_items(f7, src, NIS, n_nis)

    # ---------------------------------------------------------------- main
    # The automaton and the item map live in their own module; every
    # validator conjunct gets a module of its own (one `lean` process each,
    # so the kernel-reduction memory is the maximum over the conjuncts, not
    # their sum: a single process checking all 13 reached 58 GB and was
    # OOM-killed on a 62 GB machine); `Parser` glues them together.
    fa = new_file(
        "Parser_auto",
        "The `Automaton` instance of the C grammar and its LR(1) item map.",
        [
            "LCC.Cparser.Parser_tables4",
            "LCC.Cparser.Parser_tables5",
            "LCC.Cparser.Parser_tables6",
            "LCC.Cparser.Parser_tables7",
        ],
    )
    fa.append("/-- Coq module `Aut` as a MenhirLib `Automaton`. -/")
    fa.append("def automaton : Automaton grammar where")
    fa.append("  noninitstate := noninitstate")
    fa.append("  NonInitStateAlph := noninitstateAlph")
    fa.append("  initstate := initstate")
    fa.append("  InitStateAlph := initstateAlph")
    fa.append("  last_symb_of_non_init_state := last_symb_of_non_init_state")
    fa.append("  start_nt := start_nt")
    fa.append("  action_table := action_table")
    fa.append("  goto_table := goto_table")
    fa.append("  past_symb_of_non_init_state := past_symb_of_non_init_state")
    fa.append("  past_state_of_non_init_state := past_state_of_non_init_state")
    fa.append("  items_of_state := items_of_state")
    fa.append("  nullable_nterm := nullable_nterm")
    fa.append("  first_nterm := first_nterm")
    fa.append("")
    fa.append("/-- The LR(1) item map of the automaton (Coq: `items_map tt`). -/")
    fa.append("def itemsMap : StateProdPosMap automaton :=")
    fa.append("  Validator_complete.items_map automaton ()")
    fa.append("")

    # Kept out of `Parser_auto` on purpose: the twelve other conjunct modules
    # import `Parser_auto`, and changing it would invalidate their (expensive)
    # builds.
    fn = new_file(
        "Parser_ntc",
        "State indexing for the state-range split of the\n"
        "  `is_non_terminal_closed` check (see `Validator_complete_split`).",
        ["LCC.Cparser.Parser_auto", "LCC.MenhirLib.Validator_complete_split"],
    )
    fn.append("/-- Index of a state, for the state-range split of the")
    fn.append("    `is_non_terminal_closed` check: the initial state is `0`,")
    fn.append("    `Ninit s` is `s.val + 1`. -/")
    fn.append("def stateIdx : automaton.state → Nat")
    fn.append("  | .Init _ => 0")
    fn.append("  | .Ninit s => s.val + 1")
    fn.append("")
    fn.append(f"theorem stateIdx_lt : ∀ s, stateIdx s < {n_nis + 1} := by")
    fn.append("  intro s")
    fn.append("  cases s with")
    fn.append("  | Init _ => show (0 : Nat) < _; decide")
    fn.append("  | Ninit s => exact Nat.succ_lt_succ s.isLt")
    fn.append("")

    validator_doc = [
        "/-! ## One validator conjunct, kernel-checked",
        "",
        "    Coq proves `safe_validator tt = true` and",
        "    `complete_validator tt = true` by a single `eq_refl`.  Here each",
        "    conjunct is checked in its own module (its own `lean` process):",
        "    Lean keeps a declaration's whole `whnf` cache alive until it is",
        "    finished, and on tables this size the memory of the conjuncts",
        "    adds up inside one process instead of taking the maximum.",
        "",
        "    `decide +kernel` rather than `rfl`: it hands the reduction straight",
        "    to the kernel instead of running it twice (once in the elaborator's",
        "    `whnf`, once in the kernel), which halves the time here.  It is",
        "    ordinary kernel reduction — it introduces no axioms, unlike",
        "    `native_decide`. -/",
        "",
        "set_option maxRecDepth 10000000",
        "set_option maxHeartbeats 0",
        "",
    ]
    part_modules: List[str] = []
    for name in SAFE_PARTS:
        if name in SAFE_CHUNK_BODIES:
            body = SAFE_CHUNK_BODIES[name]
            state_count = n_nis + 1
            bounds = [index * state_count // SAFE_CHUNKS for index in range(SAFE_CHUNKS + 1)]
            ranges = list(zip(bounds, bounds[1:]))
            chunk_modules = []
            for chunk_index, (lower, upper) in enumerate(ranges):
                chunk = new_file(
                    f"Parser_v_{name}_{chunk_index}",
                    f"Kernel check of the safety-validator conjunct `{name}`\n"
                    f"  on state indices [{lower}, {upper}) (chunk {chunk_index} of {SAFE_CHUNKS}).",
                    ["LCC.Cparser.Parser_ntc", "LCC.MenhirLib.Validator_safe_split"],
                )
                chunk_modules.append(f"LCC.Cparser.Parser_v_{name}_{chunk_index}")
                chunk.extend(validator_doc)
                chunk.append(f"theorem parser_{name}_{chunk_index} :")
                chunk.append("    Validator_safe.stateChunk automaton stateIdx")
                chunk.append(f"      (Validator_safe.{body} automaton) {lower} {upper} = true := by")
                chunk.append("  decide +kernel")
                chunk.append("")
            validator = new_file(
                f"Parser_v_{name}",
                f"The safety-validator conjunct `{name}`, glued from\n"
                f"  its {SAFE_CHUNKS} state-range chunks.",
                chunk_modules,
            )
            part_modules.append(f"LCC.Cparser.Parser_v_{name}")
            validator.append(f"theorem parser_{name} :")
            validator.append(f"    Validator_safe.{name} automaton = true :=")
            validator.append(f"  Validator_safe.{name}_of_chunks automaton")
            validator.append(f"    stateIdx {state_count} stateIdx_lt")
            validator.append("    [" + ", ".join(f"({lower}, {upper})" for lower, upper in ranges) + "]")
            validator.append("    (by decide)")
            validator.append("    (by simp only [Validator_safe.stateChunkAll,")
            validator.append("      " + ", ".join(f"parser_{name}_{index}" for index in range(SAFE_CHUNKS)) + ",")
            validator.append("      Bool.and_self, Bool.true_and, Bool.and_true])")
            validator.append("")
            continue
        fv = new_file(
            f"Parser_v_{name}",
            f"Kernel check of the safety-validator conjunct `{name}`.",
            ["LCC.Cparser.Parser_auto"],
        )
        part_modules.append(f"LCC.Cparser.Parser_v_{name}")
        fv.extend(validator_doc)
        fv.append(f"/-- Kernel-checked: the automaton satisfies `{name}`. -/")
        fv.append(f"theorem parser_{name} :")
        fv.append(f"    Validator_safe.{name} automaton = true := by")
        fv.append("  decide +kernel")
        fv.append("")
    for name, takes_im in COMPLETE_PARTS:
        arg = " itemsMap" if takes_im else ""
        if name == "is_non_terminal_closed":
            # Too big for one process (58 GB, OOM-killed): split by state
            # ranges, one module per range, glued by
            # `Validator_complete.is_non_terminal_closed_of_chunks`.
            n_states = n_nis + 1
            bounds = [i * n_states // NTC_CHUNKS for i in range(NTC_CHUNKS + 1)]
            ranges = list(zip(bounds, bounds[1:]))
            chunk_modules: List[str] = []
            for k, (lo, hi) in enumerate(ranges):
                fc = new_file(
                    f"Parser_v_{name}_{k}",
                    f"Kernel check of the completeness-validator conjunct\n"
                    f"  `{name}` restricted to the states with index in\n"
                    f"  [{lo}, {hi}) (chunk {k} of {NTC_CHUNKS}).",
                    ["LCC.Cparser.Parser_ntc"],
                )
                chunk_modules.append(f"LCC.Cparser.Parser_v_{name}_{k}")
                fc.extend(validator_doc)
                fc.append(f"/-- Kernel-checked: `{name}` on the states with index in [{lo}, {hi}). -/")
                fc.append(f"theorem parser_{name}_{k} :")
                fc.append("    Validator_complete.forallb_items automaton itemsMap")
                fc.append("      (Validator_complete.chunkPred automaton stateIdx")
                fc.append(f"        (Validator_complete.ntc_body automaton itemsMap) {lo} {hi}) = true := by")
                fc.append("  decide +kernel")
                fc.append("")
            fv = new_file(
                f"Parser_v_{name}",
                f"The completeness-validator conjunct `{name}`, glued from\n"
                f"  its {NTC_CHUNKS} state-range chunks.",
                chunk_modules,
            )
            part_modules.append(f"LCC.Cparser.Parser_v_{name}")
            fv.append(f"/-- The automaton satisfies `{name}` (glued from the per-range")
            fv.append("    kernel checks `parser_" + name + "_k`). -/")
            fv.append(f"theorem parser_{name} :")
            fv.append(f"    Validator_complete.{name} automaton{arg} = true :=")
            fv.append("  Validator_complete.is_non_terminal_closed_of_chunks automaton itemsMap")
            fv.append(f"    stateIdx {n_states} stateIdx_lt")
            fv.append("    [" + ", ".join(f"({lo}, {hi})" for lo, hi in ranges) + "]")
            fv.append("    (by decide)")
            fv.append("    (by simp only [Validator_complete.chunkAll,")
            fv.append("      " + ", ".join(f"parser_{name}_{k}" for k in range(NTC_CHUNKS)) + ",")
            fv.append("      Bool.and_self, Bool.true_and, Bool.and_true])")
            fv.append("")
            continue
        fv = new_file(
            f"Parser_v_{name}",
            f"Kernel check of the completeness-validator conjunct `{name}`.",
            ["LCC.Cparser.Parser_auto"],
        )
        part_modules.append(f"LCC.Cparser.Parser_v_{name}")
        fv.extend(validator_doc)
        fv.append(f"/-- Kernel-checked: the automaton satisfies `{name}`. -/")
        fv.append(f"theorem parser_{name} :")
        fv.append(f"    Validator_complete.{name} automaton{arg} = true := by")
        fv.append("  decide +kernel")
        fv.append("")

    fm = new_file(
        "Parser",
        "The verified C parser: the two validator theorems (glued from the\n"
        "  per-conjunct `Parser_v_*` modules) and the `translation_unit_file`\n"
        "  entry point with its correctness and completeness theorems.",
        part_modules,
    )
    fm.append("/-- Coq `Parser.safe`: the automaton passes the safety validator. -/")
    fm.append("theorem parser_safe : Main.safe_validator automaton () = true := by")
    fm.append("  simp only [Main.safe_validator, Validator_safe.is_safe,")
    fm.append("    " + ", ".join(f"parser_{n}" for n in SAFE_PARTS) + ", Bool.and_self]")
    fm.append("")
    fm.append("/-- Coq `Parser.complete`: the automaton passes the completeness")
    fm.append("    validator. -/")
    fm.append("theorem parser_complete : Main.complete_validator automaton () = true := by")
    fm.append("  simp only [Main.complete_validator, Validator_complete.is_complete,")
    fm.append("    Validator_complete.is_complete_0,")
    fm.append("    show Validator_complete.items_map automaton () = itemsMap from rfl,")
    fm.append("    " + ", ".join(f"parser_{n}" for n, _ in COMPLETE_PARTS) + ", Bool.and_self]")
    fm.append("")
    fm.append("/-- Coq `Parser.translation_unit_file`. -/")
    fm.append("def translation_unit_file (log_fuel : Nat)")
    fm.append("    (buffer : Interpreter.Buffer grammar) :")
    fm.append("    Interpreter.ParseResult automaton (List definition) :=")
    fm.append("  Main.parse automaton parser_safe .Init'0 log_fuel buffer")
    fm.append("")
    fm.append("/-- Coq `Parser.translation_unit_file_correct`. -/")
    fm.append("theorem translation_unit_file_correct (log_fuel : Nat)")
    fm.append("    (buffer : Interpreter.Buffer grammar) :")
    fm.append("    match translation_unit_file log_fuel buffer with")
    fm.append("    | .Parsed_pr sem buffer_new =>")
    fm.append("        ∃ (word : List grammar.token)")
    fm.append("          (tree : ParseTree grammar (.NT .translation_unit_file'nt) word),")
    fm.append("          buffer = word ++ buffer_new ∧ pt_sem tree = sem")
    fm.append("    | _ => True := by")
    fm.append("  have h := Main.parse_correct automaton parser_safe .Init'0 log_fuel buffer")
    fm.append("  rcases hp : translation_unit_file log_fuel buffer with _ | _ | ⟨sem, buf⟩")
    fm.append("  · trivial")
    fm.append("  · trivial")
    fm.append("  · rw [show Main.parse automaton parser_safe .Init'0 log_fuel buffer")
    fm.append("        = .Parsed_pr sem buf from hp] at h")
    fm.append("    exact h")
    fm.append("")
    fm.append("/-- Coq `Parser.translation_unit_file_complete`. -/")
    fm.append("theorem translation_unit_file_complete (log_fuel : Nat)")
    fm.append("    (word : List grammar.token) (buffer_end : Interpreter.Buffer grammar)")
    fm.append("    (tree : ParseTree grammar (.NT .translation_unit_file'nt) word) :")
    fm.append("    match translation_unit_file log_fuel (word ++ buffer_end) with")
    fm.append("    | .Fail_pr_full _ _ => False")
    fm.append("    | .Parsed_pr output_res buffer_end_res =>")
    fm.append("        output_res = pt_sem tree ∧ buffer_end_res = buffer_end ∧")
    fm.append("        pt_size tree ≤ 2 ^ log_fuel")
    fm.append("    | .Timeout_pr => 2 ^ log_fuel < pt_size tree := by")
    fm.append("  have h := Main.parse_complete automaton parser_safe .Init'0 log_fuel word")
    fm.append("    buffer_end parser_complete tree")
    fm.append("  rcases hp : translation_unit_file log_fuel (word ++ buffer_end) with")
    fm.append("    ⟨st, tok⟩ | _ | ⟨sem, buf⟩ <;>")
    fm.append("    rw [show Main.parse automaton parser_safe .Init'0 log_fuel")
    fm.append("        (word ++ buffer_end) = _ from hp] at h <;>")
    fm.append("    exact h")
    fm.append("")

    # ---------------------------------------------------------------- write
    os.makedirs(args.out, exist_ok=True)
    for name, buf in files.items():
        buf.append("end LCC.Cparser.Parser")
        buf.append("")
        path = os.path.join(args.out, name + ".lean")
        text = "\n".join(buf)
        with open(path, "w") as fh:
            fh.write(text)
        print(f"{path}: {text.count(chr(10))} lines, {len(text)} bytes")


# --------------------------------------------------------------------------
# Emitters for the bulky tables
# --------------------------------------------------------------------------


def table_leaves(lines: List[str], NIS: Dict[str, int], n: int, render) -> List[str]:
    """Turn a `match` on `noninitstate` into an index-ordered leaf list."""
    leaves: List[str] = [None] * n  # type: ignore[list-item]
    for pat, rhs in match_arms(lines):
        leaves[NIS[pat]] = render(rhs)
    missing = [i for i, v in enumerate(leaves) if v is None]
    if missing:
        raise SystemExit(f"incomplete noninitstate table, missing {missing[:5]}")
    return leaves


def dotted_list(items: str) -> str:
    """`[A't; B't]` -> `[.A't, .B't]`."""
    inner = items.strip()[1:-1].strip()
    if not inner:
        return "[]"
    return "[" + ", ".join("." + s.strip() for s in inner.split(";")) + "]"


def symbol_term(s: str) -> str:
    s = s.strip()
    m = re.match(r"^(T|NT)\s+([A-Za-z_][A-Za-z0-9_']*)$", s)
    if not m:
        raise SystemExit(f"cannot parse symbol {s!r}")
    return f".{m.group(1)} .{m.group(2)}"


def emit_prod_contents(buf: List[str], R: Renderer, lines: List[str]) -> None:
    body = "\n".join(lines)
    body = body[body.index("match p with"):]
    entries = re.split(r"^\s*\|\s*(Prod'[A-Za-z0-9_']*)\s*=>\s*box\s*$", body, flags=re.MULTILINE)
    buf.append("/-- Coq `prod_contents`: for each production, its left-hand side,")
    buf.append("    its reversed right-hand side, and its semantic action. -/")
    buf.append("def prod_contents (p : production) :")
    buf.append("    Σ pc : nonterminal × List symbol,")
    buf.append("      arrows_right (symbol_semantic_type (.NT pc.1))")
    buf.append("        (pc.2.map symbol_semantic_type) :=")
    buf.append("  match p with")
    count = 0
    for i in range(1, len(entries), 2):
        name = entries[i]
        text = re.sub(r"^\s*end\.\s*$", "", entries[i + 1], flags=re.MULTILINE)
        m = re.match(r"\s*\(\s*([A-Za-z_][A-Za-z0-9_']*'nt)\s*,\s*(\[.*?\])%list\s*\)\s*", text, re.DOTALL)
        if not m:
            raise SystemExit(f"cannot parse prod_contents header of {name}: {text[:200]!r}")
        lhs = m.group(1)
        rhs_items = m.group(2).strip()[1:-1].strip()
        syms = [symbol_term(s) for s in rhs_items.split(";") if s.strip()]
        action = text[m.end():].strip()
        assert action.startswith("(") and action.endswith(")"), action[:80]
        buf.append(f"  | .{name} =>")
        buf.append(f"    ⟨(.{lhs}, [{', '.join(syms)}]),")
        buf.append(f"     {R.term_str(action[1:-1])}⟩")
        count += 1
    buf.append("")
    print(f"  prod_contents: {count} productions", file=sys.stderr)


def emit_action_table(buf: List[str], lines: List[str], NIS: Dict[str, int], n: int) -> None:
    body = "\n".join(lines)
    body = body[body.index("match state with"):]
    entries = re.split(r"^\s*\|\s*(Init Init'\d+|Ninit Nis'\d+)\s*=>\s*", body, flags=re.MULTILINE)
    init_rows: List[Tuple[str, str]] = []
    leaves: List[str] = [None] * n  # type: ignore[list-item]
    lookaheads: List[Tuple[str, List[Tuple[str, str]]]] = []
    for i in range(1, len(entries), 2):
        st, rhs = entries[i], entries[i + 1]
        stname = st.replace(" ", "_").replace("'", "_")
        m = re.match(r"\s*Default_reduce_act\s+(Prod'[A-Za-z0-9_']*)", rhs)
        if m:
            act = f".Default_reduce_act .{m.group(1)}"
        else:
            if not rhs.lstrip().startswith("Lookahead_act"):
                raise SystemExit(f"unexpected action for {st}: {rhs[:120]!r}")
            arms: List[Tuple[str, str]] = []
            for am in re.finditer(r"^\s*\|\s*([A-Za-z_][A-Za-z0-9_']*'t|_)\s*=>\s*(.*)$", rhs, re.MULTILINE):
                pat, a = am.group(1), am.group(2).strip()
                sm = re.match(r"Shift_act\s+(Nis'\d+)\s+\(eq_refl _\)", a)
                rm = re.match(r"Reduce_act\s+(Prod'[A-Za-z0-9_']*)", a)
                if sm:
                    arms.append((pat, f".Shift_act (nis {NIS[sm.group(1)]}) rfl"))
                elif rm:
                    arms.append((pat, f".Reduce_act .{rm.group(1)}"))
                elif a.startswith("Fail_act"):
                    arms.append((pat, ".Fail_act"))
                else:
                    raise SystemExit(f"unexpected lookahead action {a!r}")
            lookaheads.append((stname, arms))
            act = f".Lookahead_act lookahead_{stname}"
        if st.startswith("Init"):
            init_rows.append((st.split()[1], act))
        else:
            leaves[NIS[st.split()[1]]] = act

    missing = [i for i, v in enumerate(leaves) if v is None]
    if missing:
        raise SystemExit(f"incomplete action_table, missing indices {missing[:5]}")

    for stname, arms in lookaheads:
        buf.append(f"/-- Lookahead row of Coq `action_table` for state `{stname}`. -/")
        buf.append(f"def lookahead_{stname} (t : terminal) :")
        buf.append("    LookaheadAction grammar noninitstate last_symb_of_non_init_state t :=")
        buf.append("  match t with")
        for pat, a in arms:
            buf.append(f"  | {'_' if pat == '_' else '.' + pat} => {a}")
        buf.append("")

    buf.append("/-- Coq `action_table` on non-initial states, keyed by state index. -/")
    buf.append("def action_table_aux (n : Nat) :")
    buf.append("    Action grammar noninitstate last_symb_of_non_init_state :=")
    buf.append("  " + if_tree(leaves, "n", "  "))
    buf.append("")
    buf.append("/-- Coq `action_table`. -/")
    buf.append("def action_table : state →")
    buf.append("    Action grammar noninitstate last_symb_of_non_init_state")
    for name, act in init_rows:
        buf.append(f"  | .Init .{name} => {act}")
    buf.append("  | .Ninit n => action_table_aux n.val")
    buf.append("")
    print(f"  action_table: {len(init_rows)} initial + {n} non-initial rows "
          f"({len(lookaheads)} with lookahead)", file=sys.stderr)


def emit_goto_table(buf: List[str], lines: List[str], NIS: Dict[str, int], n: int) -> None:
    body = "\n".join(lines)
    body = body[body.index("match state, nt"):]
    per_state: Dict[str, List[Tuple[str, str]]] = {}
    order: List[str] = []
    for m in re.finditer(
        r"\|\s*(Init Init'\d+|Ninit Nis'\d+)\s*,\s*([A-Za-z_][A-Za-z0-9_']*'nt)\s*=>\s*"
        r"(None|Some \(exist _ (Nis'\d+) \(eq_refl _\)\))",
        body,
    ):
        st, nt, rhs, tgt = m.group(1), m.group(2), m.group(3), m.group(4)
        if st not in per_state:
            per_state[st] = []
            order.append(st)
        per_state[st].append((nt, "none" if rhs == "None" else f"some ⟨nis {NIS[tgt]}, rfl⟩"))

    buf.append("/-- The result type of Coq `goto_table`. -/")
    buf.append("abbrev GotoResult (nt : nonterminal) : Type :=")
    buf.append("  Option { s : noninitstate // Symbol.NT nt = last_symb_of_non_init_state s }")
    buf.append("")
    buf.append("/-- The empty row of Coq `goto_table`. -/")
    buf.append("def goto_none (nt : nonterminal) : GotoResult nt := none")
    buf.append("")
    for st in order:
        stname = st.replace(" ", "_").replace("'", "_")
        buf.append(f"/-- Row of Coq `goto_table` for state `{stname}`. -/")
        buf.append(f"def goto_{stname} (nt : nonterminal) : GotoResult nt :=")
        buf.append("  match nt with")
        for nt, rhs in per_state[st]:
            buf.append(f"  | .{nt} => {rhs}")
        buf.append("  | _ => none")
        buf.append("")

    leaves = ["goto_none"] * n
    init_rows = []
    for st in order:
        stname = st.replace(" ", "_").replace("'", "_")
        if st.startswith("Init"):
            init_rows.append((st.split()[1], f"goto_{stname}"))
        else:
            leaves[NIS[st.split()[1]]] = f"goto_{stname}"
    buf.append("/-- Coq `goto_table` on non-initial states, keyed by state index. -/")
    buf.append("def goto_table_aux (n : Nat) : ∀ nt : nonterminal, GotoResult nt :=")
    buf.append("  " + if_tree(leaves, "n", "  "))
    buf.append("")
    buf.append("/-- Coq `goto_table`. -/")
    buf.append("def goto_table : state → ∀ nt : nonterminal, GotoResult nt")
    for name, row in init_rows:
        buf.append(f"  | .Init .{name} => {row}")
    buf.append("  | .Ninit n => goto_table_aux n.val")
    buf.append("")
    print(f"  goto_table: {len(order)} non-empty rows, "
          f"{sum(len(v) for v in per_state.values())} entries", file=sys.stderr)


def emit_state_sets(buf: List[str], src: Source, NIS: Dict[str, int], n: int) -> None:
    count = 0
    for m, lines in src.sections(r"^Definition (state_set_\d+) \(s:state\)"):
        name = m.group(1)
        body = "\n".join(lines)
        has_init = False
        mask = 0
        for p in re.findall(r"(Init Init'\d+|Ninit Nis'\d+)", body):
            kind, st = p.split()
            if kind == "Init":
                has_init = True
            else:
                mask |= 1 << NIS[st]
        buf.append(f"/-- Coq `{name}`, as a bitmask over the state indices. -/")
        buf.append(f"def {name} : state → Bool")
        buf.append(f"  | .Init _ => {str(has_init).lower()}")
        buf.append(f"  | .Ninit s => Nat.testBit 0x{mask:x} s.val")
        buf.append("")
        count += 1
    print(f"  state sets: {count}", file=sys.stderr)


def emit_items(buf: List[str], src: Source, NIS: Dict[str, int], n: int) -> None:
    nsets = 0
    for m, lines in src.sections(r"^Definition (lookahead_set_\d+) : list terminal"):
        name = m.group(1)
        body = " ".join(l.strip() for l in lines[1:])
        lm = re.search(r"(\[.*?\])%list", body)
        buf.append(f"/-- Coq `{name}`. -/")
        buf.append(f"def {name} : List terminal := {dotted_list(lm.group(1))}")
        buf.append("")
        nsets += 1

    nitems = 0
    for m, lines in src.sections(r"^Definition (items_of_state_\d+) : list item"):
        name = m.group(1)
        body = "\n".join(lines[1:])
        items = []
        for im in re.finditer(
            r"\{\|\s*prod_item\s*:=\s*(Prod'[A-Za-z0-9_']*)\s*;\s*dot_pos_item\s*:=\s*(\d+)\s*;"
            r"\s*lookaheads_item\s*:=\s*(lookahead_set_\d+)\s*\|\}",
            body,
        ):
            items.append(f"⟨.{im.group(1)}, {im.group(2)}, {im.group(3)}⟩")
        buf.append(f"/-- Coq `{name}`. -/")
        buf.append(f"def {name} : List (Item grammar) :=")
        buf.append("  [" + ",\n   ".join(items) + "]" if items else "  []")
        buf.append("")
        nitems += 1

    _, ios = src.section(r"^Definition items_of_state \(s:state\)")
    leaves: List[str] = [None] * n  # type: ignore[list-item]
    init_rows = []
    for pat, rhs in match_arms(ios):
        kind, st = pat.split()
        row = rhs.rstrip(".")
        if kind == "Init":
            init_rows.append((st, row))
        else:
            leaves[NIS[st]] = row
    missing = [i for i, v in enumerate(leaves) if v is None]
    if missing:
        raise SystemExit(f"incomplete items_of_state, missing {missing[:5]}")
    buf.append("/-- Coq `items_of_state` on non-initial states, keyed by state index. -/")
    buf.append("def items_of_state_aux (n : Nat) : List (Item grammar) :=")
    buf.append("  " + if_tree(leaves, "n", "  "))
    buf.append("")
    buf.append("/-- Coq `items_of_state`. -/")
    buf.append("def items_of_state : state → List (Item grammar)")
    for name, row in init_rows:
        buf.append(f"  | .Init .{name} => {row}")
    buf.append("  | .Ninit n => items_of_state_aux n.val")
    buf.append("")
    print(f"  lookahead sets: {nsets}, item sets: {nitems}", file=sys.stderr)


if __name__ == "__main__":
    main()
