#!/usr/bin/env python3
"""Fail if any verified Lean source uses a forbidden construct.

Lean comments (nested /- ... -/ block comments, including doc comments, and -- line comments)
are stripped first, so prose that merely *mentions* e.g. `sorry` is not flagged. String literals
are kept as code (conservative).
"""
import pathlib, re, sys

FORBIDDEN = re.compile(
    r"\bsorry\b|\badmit\b|native_decide|^\s*(?:private\s+|protected\s+)?axiom\s"
    r"|implemented_by|@\[extern|trustCompiler|debug\.skipKernelTC|ofReduceBool",
    re.MULTILINE)

def strip_comments(src: str) -> str:
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth:
            if src.startswith("-/", i):
                depth -= 1; i += 2; continue
            if src[i] == "\n":
                out.append("\n")
            i += 1; continue
        if src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
            continue
        out.append(src[i]); i += 1
    return "".join(out)

def main(root: str = ".") -> int:
    bad = 0
    for p in sorted(pathlib.Path(root).rglob("*.lean")):
        parts = p.parts
        if ".lake" in parts or "_build" in parts:
            continue
        code = strip_comments(p.read_text(encoding="utf-8"))
        for ln, line in enumerate(code.splitlines(), 1):
            if FORBIDDEN.search(line):
                print(f"{p}:{ln}: {line.strip()}"); bad += 1
    print(f"scanned; {bad} forbidden construct(s) found")
    return 1 if bad else 0

if __name__ == "__main__":
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else "."))
