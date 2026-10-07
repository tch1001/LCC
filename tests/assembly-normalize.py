#!/usr/bin/env python3
"""Recognize only CompCert string-literal label/order assembly variance."""

import argparse
import hashlib
import pathlib
import re
import sys


LITERAL_BLOCK = re.compile(
    r'\t\.section\t\.rodata\.str1\.1,"aMS",@progbits,1\n'
    r"\t\.align\t1\n"
    r"(?P<label>__stringlit_[0-9]+):\n"
    r"\t\.ascii\t(?P<payload>[^\n]+)\n"
    r"\t\.type\t(?P=label), @object\n"
    r"\t\.size\t(?P=label), \. - (?P=label)\n"
)
LITERAL_NAME = re.compile(r"__stringlit_[0-9]+")


class ParseError(Exception):
    pass


def canonicalize(path: pathlib.Path) -> tuple[int, list[str], str]:
    labels: dict[str, str] = {}
    payloads: list[str] = []

    def remove_block(match: re.Match[str]) -> str:
        label = match.group("label")
        payload = match.group("payload")
        if label in labels:
            raise ParseError(f"{path}: duplicate literal label {label}")
        labels[label] = payload
        payloads.append(payload)
        return ""

    body, count = LITERAL_BLOCK.subn(
        remove_block, path.read_text(encoding="utf-8")
    )
    if ".rodata.str1.1" in body:
        raise ParseError(f"{path}: unparsed string-literal section")
    if len(set(payloads)) != len(payloads):
        raise ParseError(f"{path}: duplicate literal payloads are outside this classifier")
    unresolved = sorted(set(LITERAL_NAME.findall(body)) - labels.keys())
    if unresolved:
        raise ParseError(f"{path}: unresolved string labels: {unresolved}")

    canonical_names = {
        payload: f"__literal_{index}"
        for index, payload in enumerate(sorted(payloads), start=1)
    }

    def rename(match: re.Match[str]) -> str:
        return canonical_names[labels[match.group(0)]]

    body = LITERAL_NAME.sub(rename, body)
    canonical = "\n".join(sorted(payloads)) + "\n---BODY---\n" + body
    return count, payloads, canonical


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("left", type=pathlib.Path)
    parser.add_argument("right", type=pathlib.Path)
    parser.add_argument("--write-left", type=pathlib.Path)
    parser.add_argument("--write-right", type=pathlib.Path)
    parser.add_argument("--report", action="store_true")
    args = parser.parse_args()

    try:
        left_count, left_payloads, left = canonicalize(args.left)
        right_count, right_payloads, right = canonicalize(args.right)
    except (OSError, UnicodeError, ParseError) as error:
        print(error, file=sys.stderr)
        return 2

    if left_count != right_count or sorted(left_payloads) != sorted(right_payloads):
        print("string-literal block multisets differ", file=sys.stderr)
        return 1
    if left != right:
        print("assembly differs beyond string-literal permutation/renaming", file=sys.stderr)
        return 1

    if args.write_left is not None:
        args.write_left.write_text(left, encoding="utf-8")
    if args.write_right is not None:
        args.write_right.write_text(right, encoding="utf-8")
    if args.report:
        digest = hashlib.sha256(left.encode("utf-8")).hexdigest()
        print(f"{left_count}\t{digest}")
    else:
        print("string-labels")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
