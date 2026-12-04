#!/usr/bin/env python3
"""Mutation test for scripts/audit.py.

Reading the audit output and believing it is exactly the failure mode the audit exists to prevent,
so every check must be shown to FIRE when the condition it asserts is violated.

Two groups, handled differently:

* STATIC mutations mutate a throwaway copy of the tree (no .lake needed).
* BUILD-DEPENDENT mutations mutate the real tree in place and restore it in a finally block,
  because they need the compiled library and a user-level Windows process cannot create symlinks
  to reuse one.

A mutation whose check the audit SKIPPED is reported as SKIPPED, not as fired: a condition that was
never exercised is not a condition that was verified.
"""

import io
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WITH_BUILD = "--with-build" in sys.argv

STATIC = []
INPLACE = []


def static(name, expect):
    def deco(fn):
        STATIC.append((name, expect, fn))
        return fn
    return deco


def inplace(name, expect, rel_path):
    def deco(fn):
        INPLACE.append((name, expect, rel_path, fn))
        return fn
    return deco


def run_audit(tree):
    r = subprocess.run([sys.executable, os.path.join("scripts", "audit.py")],
                       cwd=tree, capture_output=True, encoding="utf-8", errors="replace")
    return r.returncode, (r.stdout or "") + (r.stderr or "")


def copytree(src, dst):
    shutil.copytree(src, dst, ignore=shutil.ignore_patterns(".lake", ".git", "__pycache__"))


def edit(path, fn):
    body = io.open(path, encoding="utf-8").read()
    io.open(path, "w", encoding="utf-8", newline=chr(10)).write(fn(body))


@static("add a module", "module count")
def _(t):
    io.open(os.path.join(t, "HodgeStatement", "Extra.lean"), "w").write("import HodgeStatement.Faithful\n")


@static("delete the entry point", "entry point present")
def _(t):
    os.remove(os.path.join(t, "HodgeStatement", "Faithful.lean"))


@static("modify a vendored upstream file", "vendored files byte-identical to upstream")
def _(t):
    edit(os.path.join(t, "HodgeStatement", "SanityChecks.lean"), lambda s: s + "\n-- tampered\n")


@static("reintroduce a v4.31 workaround", "no v4.31 compatibility workarounds")
def _(t):
    edit(os.path.join(t, "HodgeStatement", "ConiveauMono.lean"),
         lambda s: "set_option backward.isDefEq.respectTransparency false\n" + s)


@static("inject a real sorry", "no sorry in the library")
def _(t):
    edit(os.path.join(t, "HodgeStatement", "ConiveauLattice.lean"),
         lambda s: s.replace("end HodgeStatement",
                             "theorem injected_sorry : (1 : Nat) = 2 := by sorry\n\nend HodgeStatement"))


@static("rename a prose-cited theorem", "prose-cited names resolve (decls or modules)")
def _(t):
    edit(os.path.join(t, "HodgeStatement", "CoefficientInjectivity.lean"),
         lambda s: s.replace("theorem bettiToComplex_injective", "theorem bettiToComplex_inj_renamed"))


@static("declare an axiom", "no escape hatches (axiom/unsafe/admit/native_decide)")
def _(t):
    edit(os.path.join(t, "HodgeStatement", "SpanSingleton.lean"),
         lambda s: s.replace("end HodgeStatement",
                             "axiom injected_axiom : (1 : Nat) = 2\n\nend HodgeStatement"))


@static("use admit", "no escape hatches (axiom/unsafe/admit/native_decide)")
def _(t):
    edit(os.path.join(t, "HodgeStatement", "EmptyComplement.lean"),
         lambda s: s.replace("end HodgeStatement",
                             "theorem injected_admit : (1 : Nat) = 2 := by admit\n\nend HodgeStatement"))


@static("wrong module count in README", "README module count matches the tree")
def _(t):
    """Bump whatever number the README currently claims.

    This used to hard-code the literal "20 -> 21".  When the README legitimately became 21, the
    substitution matched nothing, the mutation silently did nothing, and the check reported
    "DID NOT FIRE" -- a stale mutation that looks like a broken check.  Matching the number with a
    regex means the mutation cannot go stale as the tree changes.
    """
    import re
    path = os.path.join(t, "README.md")
    body = io.open(path, encoding="utf-8").read()
    m = re.search(r"(The )([0-9]+)( extra modules prove)", body)
    if m is None:
        raise AssertionError("README no longer contains the phrase this mutation targets")
    n = int(m.group(2)) + 1
    body = body[:m.start()] + m.group(1) + str(n) + m.group(3) + body[m.end():]
    io.open(path, "w", encoding="utf-8", newline=chr(10)).write(body)


@inplace("make the negative probe provable", "negative-control probe fails as intended",
         "Probes/Negative.lean")
def _(s):
    """Replace the whole example with a trivially provable one.

    Two earlier versions of this mutation did not actually fire, and both failures were instructive:

    1. changing the tactic to `simp` does not prove `complexify ⊤ = ⊤`, so the probe still
       failed and the mutation looked inert;
    2. replacing the statement with `complexify ⊥ = ⊥` and citing `complexify_bot X` fails to
       elaborate because `complexify_bot` takes `k : ℕ` while the example's `k : ℤ`.

    Using a statement with no library dependency at all removes both traps: what is being tested is
    the audit's reaction to a *compiling* probe, not the arithmetic of the probe.
    """
    return s.replace(
        """example {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℤ) :
    complexify (⊤ : Submodule ℚ (BettiQ X.topCat k)) = ⊤ := by
  rw [complexify]
  simp""",
        """example : (1 : Nat) = 1 := rfl""")


def main():
    rc, base = run_audit(ROOT)
    print("baseline audit exit=%d" % rc)
    if rc != 0:
        for line in base.splitlines():
            if "FAIL" in line or "summary" in line:
                print("    " + line)
        print("")
        print("BASELINE DOES NOT PASS -- mutation results would be meaningless.")
        return 1

    fired = 0
    missed = 0
    skipped = 0
    tmp = tempfile.mkdtemp(prefix="hodge-mut-")
    try:
        for name, expect, fn in STATIC:
            if "SKIP  " + expect in base:
                print("SKIP  %-52s audit skipped that check" % name)
                skipped += 1
                continue
            mutant = os.path.join(tmp, "m")
            shutil.rmtree(mutant, ignore_errors=True)
            copytree(ROOT, mutant)
            fn(mutant)
            mrc, out = run_audit(mutant)
            ok = ("FAIL  " + expect) in out and mrc != 0
            if ok:
                fired += 1
                print("OK    %-52s -> fired (exit=%d)" % (name, mrc))
            else:
                missed += 1
                print("MISS  %-52s -> DID NOT FIRE (exit=%d)" % (name, mrc))
                for line in out.splitlines():
                    if "FAIL" in line or "summary" in line:
                        print("        " + line)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)

    for name, expect, rel, fn in INPLACE:
        if not WITH_BUILD:
            print("SKIP  %-52s needs --with-build" % name)
            skipped += 1
            continue
        if "SKIP  " + expect in base:
            print("SKIP  %-52s audit skipped that check" % name)
            skipped += 1
            continue
        target = os.path.join(ROOT, rel)
        body = io.open(target, encoding="utf-8").read()
        try:
            io.open(target, "w", encoding="utf-8", newline=chr(10)).write(fn(body))
            irc, out = run_audit(ROOT)
        finally:
            io.open(target, "w", encoding="utf-8", newline=chr(10)).write(body)
        ok = ("FAIL  " + expect) in out and irc != 0
        if ok:
            fired += 1
            print("OK    %-52s -> fired (exit=%d)" % (name, irc))
        else:
            missed += 1
            print("MISS  %-52s -> DID NOT FIRE (exit=%d)" % (name, irc))
            for line in out.splitlines():
                if "FAIL" in line or "summary" in line:
                    print("        " + line)

    total = len(STATIC) + len(INPLACE)
    print("")
    print("mutations=%d fired=%d missed=%d skipped=%d" % (total, fired, missed, skipped))
    return 1 if missed else 0


if __name__ == "__main__":
    sys.exit(main())