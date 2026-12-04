#!/usr/bin/env python3
"""Axiom audit: every declared theorem must rest only on Lean's three standard axioms.

Run after the library is built:

    lake env lean AxiomAudit.lean > axioms.txt
    python3 scripts/axiom_audit.py axioms.txt

The whitelist is a whitelist, not a blacklist of "sorryAx".  A blacklist would let a custom
`axiom foo : False` through silently, which is precisely the failure mode that matters: the
library would compile, `#print axioms` would list `foo`, and nobody would be looking for it.

Exit 0 iff every axiom printed is in ALLOWED and at least one theorem was checked -- a file with
no output at all must not pass.
"""

import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
KNOWN = {"propext", "Classical.choice", "Quot.sound", "sorryAx"}


def parse(text):
    """Return the set of axiom names appearing inside [...] of each #print axioms line."""
    found = set()
    for line in text.splitlines():
        m = re.search(r"\[([^\]]*)\]", line)
        if not m:
            continue
        for name in m.group(1).split(","):
            name = name.strip()
            if name:
                found.add(name)
    return found


def main(argv):
    if len(argv) != 2:
        print("usage: axiom_audit.py <file with #print axioms output>")
        return 2
    text = open(argv[1], encoding="utf-8").read()

    declared = re.findall(r"^'([^']+)'", text, re.M)
    if not declared:
        print("NO THEOREMS CHECKED -- empty or malformed input; this must not pass")
        return 1

    got = parse(text)
    unknown = sorted(got - KNOWN)
    if unknown:
        print("UNEXPECTED axiom names (not standard, not sorryAx): %s" % ", ".join(unknown))
        print("This is the case a sorryAx blacklist would miss.")
        return 1

    if "sorryAx" in got:
        print("sorryAx present: some proof was not completed")
        return 1

    extra = sorted(got - ALLOWED)
    if extra:
        print("axioms outside the allowed set: %s" % ", ".join(extra))
        return 1

    print("axioms: %s" % sorted(got))
    print("theorems checked: %d" % len(declared))
    print("axiom audit: OK")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
