#!/usr/bin/env python3
"""Specialise the target-independent backend passes of LCC/Backend to a target.

CompCert compiles one copy of backend/*.v against the Op, Machregs and
Conventions1 modules of the configured architecture. LCC/Backend is that copy
for x86-64. This script produces the copy for another target: it applies
the renamings and the listed edits of tools/specialise_<target>.py to the
x86-64 source and writes LCC/<Target>/<Module>.lean. The outputs are ordinary
committed Lean files, checked by the kernel; the script is not trusted.

  tools/specialise.py aarch64 [Module ...]   write the outputs
  tools/specialise.py aarch64 --check        fail if a committed output differs

The keys of a module are described where specialise() reads them. `share`
lists declarations that the target takes from the source module instead of
getting a copy: target-independent syntax and state.

Every edit must match the stated number of times, so a change to the shared
source that affects an edit is reported instead of being silently dropped.
"""
import argparse
import importlib.util
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

COMMAND = re.compile(
    r"(?:/--|/-!|@\[|private |protected |noncomputable |local |scoped |theorem |lemma |def |abbrev |"
    r"structure |inductive |class |instance |example |macro |syntax |open |section|namespace |end\b|"
    r"variable |universe |omit |include |set_option |attribute |mutual|#|--|/-)")


TEST = re.compile(r"^(?:#guard|#eval|example)\b", re.M)


def items(text):
    """Split a file into its top-level commands, each with the docstring,
    attributes and `omit ... in` lines in front of it."""
    lines = text.splitlines(keepends=True)
    out, current, open_prefix, in_comment = [], [], False, False
    for line in lines:
        if in_comment:
            current.append(line)
            in_comment = "-/" not in line
            continue
        if COMMAND.match(line):
            if current and not open_prefix:
                out.append("".join(current))
                current = []
            prefix = re.match(r"/--|@\[|(?:omit|set_option|open) .* in$|--", line.rstrip())
            open_prefix = bool(prefix)
            if line.startswith(("/--", "/-")) and "-/" not in line:
                in_comment = True
        current.append(line)
    out.append("".join(current))
    return out


def declared_name(item):
    m = re.search(
        r"^(?:(?:private|protected|noncomputable|local|scoped) )*"
        r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|macro) ([^\s:({\[]+)",
        item, re.M)
    return m.group(1) if m else None


class Failure(Exception):
    pass


def replace(text, old, new, count, where):
    found = text.count(old)
    if found == 0 or (count is not None and found != count):
        raise Failure(f"{where}: expected {count or 'some'} match(es), found {found}, for\n{old}")
    return text.replace(old, new)


def exchange(text, pairs, unqualified):
    """Exchange the two names of every pair; a name is a whole identifier.
    The pairs in `unqualified` do not apply to the last part of A.b."""
    for before, some in ((r"(?<!\w)", pairs), (r"(?<![\w.])", unqualified)):
        table = {a: b for pair in some for a, b in (pair, pair[::-1])}
        names = "|".join(sorted(map(re.escape, table), key=len, reverse=True))
        text = re.sub(rf"{before}(?:{names})(?![\w'])", lambda m: table[m.group(0)], text)
    return text


def swap(text, spec, source):
    """Exchange the proofs of the 32-bit and 64-bit versions of theorems: each
    becomes the renamed text of the other. It keeps its place, except for the
    pairs in `late`, which exchange their places too."""
    parts = items(text)
    names = [declared_name(item) for item in parts]
    for a, b in spec["theorems"]:
        if names.count(a) != 1 or names.count(b) != 1:
            raise Failure(f"{source}: no unique pair {a}, {b}")
        i, j = names.index(a), names.index(b)
        for k in (i, j):
            parts[k] = exchange(parts[k], spec["names"], [*spec["theorems"], *spec["unqualified"]])
            for pattern, new in spec.get("then", ()):
                parts[k] = re.sub(pattern, new, parts[k])
        if a not in spec.get("late", ()):
            parts[i], parts[j] = parts[j], parts[i]
    return "".join(parts)


def patch(text, path, source):
    """Replace declarations by those of the same name in the file at `path`.
    One that has no counterpart goes in front of the next one that has; a
    trailing one goes to the end of the file's last namespace."""
    parts = items(text)
    names = [declared_name(item) for item in parts]
    new = items(path.read_text())
    added = []
    for item in new:
        name = declared_name(item)
        if name is None:
            if item.strip():
                raise Failure(f"{path}: no name in\n{item}")
            continue
        item = item.strip() + "\n\n"
        found = [i for i, n in enumerate(names) if n == name]
        if len(found) > 1:
            raise Failure(f"{source}: {name} is not unique")
        if not found:
            added.append(item)
            continue
        parts[found[0]] = "".join(added) + item
        added = []
    if added:
        raise Failure(f"{path}: nothing after\n{added[-1]}")
    return "".join(parts)


def specialise(target, name):
    spec = target.MODULES[name]
    source = spec.get("source", f"{spec.get('dir', 'LCC/Backend')}/{name}.lean")
    text = (ROOT / source).read_text().rstrip() + "\n"
    if "namespace" in spec:
        old = spec["namespace"]
        inner = spec.get("as", old.split(".")[-1])
        if f"\nend {old}\n" not in text:  # a namespace open to the end of the file
            text += f"\nend {old}\n"
        text = replace(text, f"\nnamespace {old}\n", f"\nnamespace LCC\nnamespace {inner}\n", 1, source)
        text = replace(text, f"\nend {old}\n", f"\nend {inner}\nend LCC\n", 1, source)
    if "keep" in spec:
        keep = set(spec["keep"])
        kept = []
        for item in items(text):
            d = declared_name(item)
            if d in keep:
                keep.discard(d)
                kept.append(item.rstrip() + "\n")
        if keep:
            raise Failure(f"{source}: no declaration {sorted(keep)}")
        text = "\nnamespace LCC\n\n" + "\n".join(kept) + "\nend LCC\n"
    if "from" in spec:
        if text.count(spec["from"]) != 1:
            raise Failure(f"{source}: no unique marker {spec['from']!r}")
        text = "\nnamespace LCC\n\n" + text[text.index(spec["from"]):]
    for start, stop in spec.get("cut", ()):
        if text.count(start) != 1 or text.count(stop) != 1:
            raise Failure(f"{source}: no unique markers {start!r} .. {stop!r}")
        text = text[:text.index(start)] + text[text.index(stop):]
    for first, last in spec.get("drop_ranges", ()):
        parts = items(text)
        names = [declared_name(item) for item in parts]
        if names.count(first) != 1 or names.count(last) != 1 or names.index(last) < names.index(first):
            raise Failure(f"{source}: no unique range {first} .. {last}")
        text = "".join(parts[:names.index(first)] + parts[names.index(last) + 1:])
    proofs = dict(spec.get("proofs", {}))
    if proofs:
        parts = items(text)
        for i, item in enumerate(parts):
            proof = proofs.pop(declared_name(item), None)
            if proof is not None:
                statement, found, _ = item.partition(" := by\n")
                if not found:
                    raise Failure(f"{source}: no tactic proof in\n{item}")
                parts[i] = f"{statement} := {proof}\n\n"
        if proofs:
            raise Failure(f"{source}: no theorem {sorted(proofs)}")
        text = "".join(parts)
    if "swap" in spec:
        text = swap(text, spec["swap"], source)
    if "patch" in spec:
        text = patch(text, ROOT / spec["patch"], source)
    if spec.get("untested"):
        text = "".join(item for item in items(text) if not TEST.search(item))
    shared = spec.get("share", ())
    drop = set(spec.get("drop", ())) | set(shared)
    if drop:
        kept = []
        for item in items(text):
            d = declared_name(item)
            if d in drop:
                drop.discard(d)
            else:
                kept.append(item)
        if drop:
            raise Failure(f"{source}: no declaration {sorted(drop)}")
        text = "".join(kept)

    def imported(m):
        module = m.group(1)
        return target.IMPORTS.get(module, f"import {module}") + "\n"

    text = re.sub(r"^import (\S+)\n", imported, text, flags=re.M)
    if spec.get("nested"):  # one or more namespaces LCC.X become LCC.<Target>.X
        text, moved = re.subn(r"(?m)^(namespace|end) LCC(?=[.\n])", rf"\1 LCC.{target.NAME}", text)
        if not moved:
            raise Failure(f"{source}: no namespace")
        head = max(m.end() for m in re.finditer(r"(?m)^import .*\n", text))
        text = f"{text[:head]}{spec['prelude']}{text[head:]}"
    else:
        text = replace(text, "\nnamespace LCC\n",
                       f"\nnamespace LCC.{target.NAME}\n{spec.get('prelude', target.PRELUDE)}", 1, source)
        text = replace(text, "\nend LCC\n", f"\nend LCC.{target.NAME}\n", 1, source)
    if shared:
        text = replace(text, f"\nnamespace {name}\n",
                       f"\nnamespace {name}\n\nexport LCC.{name} ({' '.join(shared)})\n", 1, source)
    for pattern, new in [*target.REGEXES, *spec.get("regexes", ())]:
        text = re.sub(pattern, new, text)
    for edit in spec.get("edits", ()):
        old, new, *count = edit
        text = replace(text, old, new, count[0] if count else 1, source)
    if "imports" in spec:
        text = "".join(f"import {m}\n" for m in spec["imports"]) + text
    script = getattr(target, "SCRIPT", target.NAME.lower())
    header = (f"/- Generated by tools/specialise.py from {source}.\n"
              f"   Edit that file or tools/specialise_{script}.py, not this one. -/\n")
    return header + text


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("target")
    ap.add_argument("modules", nargs="*")
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    path = ROOT / "tools" / f"specialise_{args.target}.py"
    module = importlib.util.spec_from_file_location("target", path)
    target = importlib.util.module_from_spec(module)
    sys.dont_write_bytecode = True
    module.loader.exec_module(target)
    status = 0
    for name in args.modules or target.MODULES:
        out = ROOT / "LCC" / getattr(target, "DIR", target.NAME) / f"{name}.lean"
        out.parent.mkdir(exist_ok=True)
        try:
            text = specialise(target, name)
        except Failure as e:
            print(e, file=sys.stderr)
            status = 1
            continue
        if args.check:
            if not out.exists() or out.read_text() != text:
                print(f"out of date: {out.relative_to(ROOT)}", file=sys.stderr)
                status = 1
        elif not out.exists() or out.read_text() != text:
            out.write_text(text)
            print(f"wrote {out.relative_to(ROOT)}")
    return status


if __name__ == "__main__":
    sys.exit(main())
