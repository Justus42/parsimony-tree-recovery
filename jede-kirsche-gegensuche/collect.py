"""Collects pairs of trees quoted anywhere in the folders of earlier counter-searches. Prints "n T | S", leaves 0..n-1."""
import ast
import pathlib
import re
import sys

root = pathlib.Path(__file__).resolve().parent.parent
seen = set()


def leaves(t):
    return [t] if isinstance(t, int) else [x for c in t for x in leaves(c)]


def binary(t):
    return isinstance(t, int) or (len(t) == 2 and all(binary(c) for c in t))


def trees(text):
    """all maximal balanced bracket terms of integers, in order"""
    i = 0
    while i < len(text):
        if text[i] == "(":
            m = re.compile(r"[0-9(),\s]+").match(text, i)
            depth, j = 0, i
            while j < m.end():
                depth += (text[j] == "(") - (text[j] == ")")
                j += 1
                if depth == 0:
                    break
            if depth == 0 and j - i > 15:
                try:
                    t = ast.literal_eval(text[i:j])
                    if binary(t):
                        yield t
                except (SyntaxError, ValueError):
                    pass
                i = j
                continue
        i += 1


for name in sys.argv[1:]:
    for f in sorted((root / name).rglob("*")):
        if f.suffix not in (".md", ".py", ".txt"):
            continue
        ts = list(trees(f.read_text()))
        for a, b in zip(ts, ts[1:]):
            la, lb = sorted(leaves(a)), sorted(leaves(b))
            if la != lb or la != list(range(len(la))) or not 7 <= len(la) <= 26:
                continue
            for x, y in ((a, b), (b, a)):
                s = f"{len(la)} {x} | {y}".replace(" ", "").replace("|", " | ")
                s = re.sub(r"^(\d+)\(", r"\1 (", s)
                if s not in seen:
                    seen.add(s)
                    print(s)
