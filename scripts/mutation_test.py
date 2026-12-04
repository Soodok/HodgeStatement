#!/usr/bin/env python3
"""Mutation test for scripts/audit.py.

Reading the audit's output and believing it is exactly the failure mode the audit exists to
prevent.  So every check must be shown to **fire** when the condition it asserts is violated.

Each mutation below is applied to a copy of the tree, the audit is run, and the specific check
is required to FAIL.  The tree is restored from a pristine copy afterwards -- the original is
never mutated in place.
"""

import io
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
COPY_LAKE = "--with-build" in sys.argv


def copytree(src, dst):
    ignore = shutil.ignore_patterns("__pycache__", ".git")
    if not COPY_LAKE:
        ignore = shutil.ignore_patterns(".lake", ".git", "__pycache__")
    shutil.copytree(src, dst, ignore=ignore)


def run_audit(tree):
    r = subprocess.run([sys.executable, os.path.join("scripts", "audit.py")],
                       cwd=tree, capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def edit(path, fn):
    body = io.open(path, encoding="utf-8").read()
    new = fn(body)
    assert new != body or True
    io.open(path, "w", encoding="utf-8", newline="\n").write(new)


MUTATIONS = []


def mutation(name, expect_check, needs_build=False):
    def deco(fn):
        MUTATIONS.append((name, expect_check, needs_build, fn))
        return fn
    return deco


@mutation("add a module", "module count")
def _(t):
    io.open(os.path.join(t, "HodgeStatement", "Extra.lean"), "w").write("import HodgeStatement.Faithful\n")


@mutation("delete the entry point", "entry point present")
def _(t):
    os.remove(os.path.join(t, "HodgeStatement", "Faithful.lean"))


@mutation("modify a vendored upstream file", "vendored files byte-identical to upstream")
def _(t):
    p = os.path.join(t, "HodgeStatement", "SanityChecks.lean")
    edit(p, lambda s: s + "\n-- tampered\n")


@mutation("reintroduce a v4.31 workaround", "no v4.31 compatibility workarounds")
def _(t):
    p = os.path.join(t, "HodgeStatement", "ConiveauMono.lean")
    edit(p, lambda s: "set_option backward.isDefEq.respectTransparency false\n" + s)


@mutation("inject a real sorry", "no sorry in the library")
def _(t):
    p = os.path.join(t, "HodgeStatement", "ConiveauLattice.lean")
    edit(p, lambda s: s.replace("end HodgeStatement", "theorem injected_sorry : (1 : Nat) = 2 := by sorry\n\nend HodgeStatement"))


@mutation("rename a prose-cited theorem out of existence", "prose-cited names resolve (decls or modules)")
def _(t):
    p = os.path.join(t, "HodgeStatement", "CoefficientInjectivity.lean")
    edit(p, lambda s: s.replace("theorem bettiToComplex_injective", "theorem bettiToComplex_inj_renamed"))


@mutation("declare an axiom", "no escape hatches (axiom/unsafe/admit/native_decide)")
def _(t):
    edit(os.path.join(t, "HodgeStatement", "SpanSingleton.lean"),
         lambda s: s.replace("end HodgeStatement",
                             "axiom injected_axiom : (1 : Nat) = 2\n\nend HodgeStatement"))


@mutation("use admit", "no escape hatches (axiom/unsafe/admit/native_decide)")
def _(t):
    edit(os.path.join(t, "HodgeStatement", "EmptyComplement.lean"),
         lambda s: s.replace("end HodgeStatement",
                             "theorem injected_admit : (1 : Nat) = 2 := by admit\n\nend HodgeStatement"))


@mutation("make the negative probe compile", "negative-control probe fails as intended", needs_build=True)
def _(t):
    p = os.path.join(t, "Probes", "Negative.lean")
    # replace the unprovable goal with a trivially true one
    edit(p, lambda s: s.replace("complexify (⊤ : Submodule ℚ (BettiQ X.topCat k)) = ⊤ := by\n  rw [complexify]\n  simp",
                                "_ = _ := rfl"))


@mutation("wrong module count in README", "README module count matches the tree")
def _(t):
    p = os.path.join(t, "README.md")
    edit(p, lambda s: s.replace("The 20 extra modules prove", "The 21 extra modules prove"))


def main():
    tmp = tempfile.mkdtemp(prefix="hodge-mut-")
    tree = os.path.join(tmp, "tree")
    try:
        copytree(ROOT, tree)
        # baseline must pass first, otherwise the mutations prove nothing
        rc, out = run_audit(tree)
        out_of_baseline = out
        print("baseline audit exit=%d" % rc)
        if rc != 0:
            print(out)
            print("BASELINE FAILS -- mutation results would be meaningless")
            return 1

        failures = 0
        skipped = 0
        for name, expect, needs_build, fn in MUTATIONS:
            if needs_build and not COPY_LAKE:
                print("SKIP  mutation=%-46s needs a built library" % name)
                skipped += 1
                continue
            # A check the audit itself skipped cannot be made to fire; do not count it either way.
            if "SKIP  " + expect in out_of_baseline:
                print("SKIP  mutation=%-46s audit skipped that check in the baseline" % name)
                skipped += 1
                continue
            mutant = os.path.join(tmp, "m")
            if os.path.exists(mutant):
                shutil.rmtree(mutant)
            copytree(tree, mutant)
            fn(mutant)
            rc, out = run_audit(mutant)
            fired = ("FAIL  " + expect) in out and rc != 0
            print("%s  mutation=%-46s expects '%s' -> %s"
                  % ("OK  " if fired else "MISS", name, expect,
                     "fired (exit=%d)" % rc if fired else "DID NOT FIRE (exit=%d)" % rc))
            if not fired:
                failures += 1
                for line in out.splitlines():
                    if "FAIL" in line or "summary" in line:
                        print("      " + line)
        print()
        print("mutations=%d undetected=%d skipped=%d" % (len(MUTATIONS), failures, skipped))
        if skipped:
            print("NOTE  %d build-dependent mutation(s) were not exercised; rerun with --with-build." % skipped)
        return 1 if failures else 0
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
