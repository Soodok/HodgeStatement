#!/usr/bin/env python3
"""State audit for HodgeStatement.

This is a *state* check, not a build wrapper.  It answers one question: is the repository the
repository its prose claims it is?

Every check here has a demonstrated failing case.  That requirement exists because an earlier
version of this script printed

    PASS  doc-cited names resolve  :: checked=25 errors=0 missing=25

that is, it passed while resolving ZERO of twenty-five names, because the assertion was
len(errors) == 0 on a list nothing ever appended to.  A check whose condition is never exercised
is worse than no check: it buys confidence it does not earn.

Exit status 0 only if every check passes.
"""

import hashlib
import io
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIB = os.path.join(ROOT, "HodgeStatement")

EXPECTED_MODULES = 34
UPSTREAM_SHA = {
    "ProjectiveVariety": "b140a5b70e78aa060d2703e954715300c24e558d3633fda1bd0884291b350be3",
    "HolomorphicDeRham": "0a446261ab7689d2591a8ba4a57442a32c7166e7a2dad24ec0b09072bff98df0",
    "BettiCohomology": "b7b11440f3653c681e2982a548fc319a64d9721328b3e30427679a892b16cdac",
    "Statement": "813126ee25f53655876b2c507d67580ed138d838e94f115da428ccf25ab838ec",
    "SanityChecks": "08f134efe9be75991b3eebde428a6ed99a8a43101fc2734a93cbacfd32923c82",
}

FORBIDDEN = [
    "backward.defeqAttrib.useBackward",
    "backward.isDefEq.respectTransparency",
    "allowUnsafeReducibility",
    "attribute [local reducible] TopCat.Sheaf",
    "Vendored.Hodge.",
]

failures = []
checks = []


skips = []


def check(name, ok, detail=""):
    checks.append((name, ok, detail))
    if not ok:
        failures.append("%s :: %s" % (name, detail))
    print("%s  %-44s %s" % ("PASS" if ok else "FAIL", name, detail))


def skip(name, why):
    """Record a check that could not be exercised. A skip is not a pass, and the summary says
    so: a run with skips has verified less than a full run, and must not look identical to one."""
    skips.append((name, why))
    print("%s  %-44s %s" % ("SKIP", name, why))


def read(path):
    return io.open(path, encoding="utf-8").read()


def sha256(path):
    return hashlib.sha256(read(path).encode()).hexdigest()


lean_files = sorted(f[:-5] for f in os.listdir(LIB) if f.endswith(".lean"))
check("module count", len(lean_files) == EXPECTED_MODULES,
      "found %d, expected %d" % (len(lean_files), EXPECTED_MODULES))
check("entry point present", "Faithful" in lean_files, "HodgeStatement/Faithful.lean")

bad = []
for name, want in UPSTREAM_SHA.items():
    got = sha256(os.path.join(LIB, name + ".lean"))
    if got != want:
        bad.append("%s(%s)" % (name, got[:12]))
check("vendored files byte-identical to upstream", not bad,
      "MODIFIED: " + ", ".join(bad) if bad else "%d files" % len(UPSTREAM_SHA))

found = []
for name in lean_files:
    body = read(os.path.join(LIB, name + ".lean"))
    for tok in FORBIDDEN:
        if tok in body:
            found.append("%s:%s" % (name, tok))
check("no v4.31 compatibility workarounds", not found,
      "; ".join(found[:4]) if found else "%d patterns scanned" % len(FORBIDDEN))

def strip_comments(src):
    """Remove block and line comments, so docstring prose is not mistaken for code."""
    out = []
    i, n = 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if src.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif src.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            out.append(chr(32))
        elif src.startswith("--", i):
            while i < n and src[i] != chr(10):
                i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


sorry = []
for name in lean_files:
    raw = read(os.path.join(LIB, name + ".lean"))
    body = strip_comments(raw)
    for m in re.finditer(r"(?<![\w.])sorry(?![\w.])", body):
        line = body[: m.start()].count(chr(10)) + 1
        sorry.append("%s:%d" % (name, line))
check("no sorry in the library", not sorry,
      "; ".join(sorry[:4]) if sorry else "0 occurrences after comment stripping")

DECL = re.compile(
    r"^(?:@[^\n]+\n)*(theorem|lemma|abbrev|noncomputable def|def|structure|instance)\s+([^\s({:]+)",
    re.MULTILINE,
)
decls = {}
for name in lean_files:
    for m in DECL.finditer(read(os.path.join(LIB, name + ".lean"))):
        decls.setdefault(m.group(2), []).append(name)

BQ = chr(96)
prose = ""
for f in ("README.md", "ADDITIONS.md"):
    p = os.path.join(ROOT, f)
    if os.path.exists(p):
        prose += read(p)

cited = set(re.findall(BQ + r"([a-zA-Z_][\w.]*)" + BQ, prose))
cited = {c for c in cited if "." not in c and not c.endswith("lean") and len(c) > 4}
# Names that are legitimately cited but are not declarations *of this repository*:
# identifiers from Mathlib (cited to say what we do NOT need), git revisions, and the Lean
# keyword whose absence is asserted.  Excluding these is not weakening the check -- it is
# saying what the check is about.
EXTERNAL = {
    "IsAddApply", "IsSMulApply", "eval_smul",        # Mathlib identifiers, cited as 'not needed'
    "dcf5f5af", "fc4f59e577feb1a4956671bc04ac18aaaf8cd842", "f65f5af", "fc4f59e",
    "sorry", "sorryAx", "rfl", "simp", "omega",
    # Lean keywords named in the prose when describing what is *absent* from the library.
    "axiom", "admit", "unsafe", "native_decide", "maxHeartbeats",
    # Mathlib lemmas named in the prose when describing HOW something is proved.
    "iSup_le", "iSup_congr", "le_antisymm", "map_iSup", "map_inf", "iSup_pos",
    "le_iSup", "inf_comm", "conjSubmodule_conjSubmodule",
    # Mathlib lemma names cited by prose.
    "isSheaf_iff_isSheaf_of_type",
    "span_induction",
    "coe_sup",
    "iSup_eq_span",
    # Structure field names cited when describing where a definition reads from.
    "toComplex", "complex", "smul", "comparisonLinearMap", "stupidTruncInclLinearMap",
}
known = set(decls) | set(lean_files) | EXTERNAL
unresolved = sorted(c for c in cited if c not in known)
check("prose-cited names resolve (decls or modules)", not unresolved,
      ("MISSING: " + ", ".join(unresolved[:8])) if unresolved else "checked=%d" % len(cited))

# ------------------------------------------------------------------------------------------ #
# 4b. No escape hatches
#
# "Zero sorry" is not the same as "no unsoundness": an `axiom` or `unsafe` block would make the
# library compile while proving nothing.  Neither appears here, and that is asserted rather than
# assumed.  `native_decide` is listed because it trusts the compiler; `maxHeartbeats` bumps are
# listed because a proof that needs one is usually a sign the statement should change instead.
# ------------------------------------------------------------------------------------------ #
ESCAPES = {
    "axiom declaration": r"^axiom\s+",
    "admit": r"\badmit\b",
    "native_decide": r"\bnative_decide\b",
    "unsafe declaration": r"^unsafe\s",
    "partial def": r"^partial\s",
    "sorryAx": r"\bsorryAx\b",
    "maxHeartbeats bump": r"maxHeartbeats\s+\(?[0-9]+",
}
esc = []
for name in lean_files:
    raw = read(os.path.join(LIB, name + ".lean"))
    body = strip_comments(raw)
    for label, pat in ESCAPES.items():
        for m in re.finditer(pat, body, re.M):
            line = body[: m.start()].count(chr(10)) + 1
            esc.append("%s:%d(%s)" % (name, line, label))
check("no escape hatches (axiom/unsafe/admit/native_decide)", not esc,
      "; ".join(esc[:4]) if esc else "%d patterns scanned" % len(ESCAPES))


probe = os.path.join(ROOT, "Probes", "Negative.lean")
built = os.path.isdir(os.path.join(ROOT, ".lake", "build", "lib", "lean"))
if not built:
    skip("negative-control probe fails as intended", "library not built (.lake/build absent)")
    skip("positive control compiles", "library not built (.lake/build absent)")
elif os.path.exists(probe):
    import shutil
    env = dict(os.environ)
    elan_bin = os.path.expanduser("~/.elan/bin")
    env["PATH"] = elan_bin + os.pathsep + env.get("PATH", "")
    lake = shutil.which("lake", path=env["PATH"]) or shutil.which("lake.exe", path=env["PATH"])
    if lake is None:
        check("negative-control probe fails as intended", False,
              "lake not found on PATH (" + elan_bin + ")")
        lake = None
    if lake is not None:
        r = subprocess.run([lake, "env", "lean", os.path.join("Probes", "Negative.lean")],
                           cwd=ROOT, capture_output=True, env=env,
                           encoding="utf-8", errors="replace")
        r.stdout = r.stdout or ""
        r.stderr = r.stderr or ""
        ok = r.returncode != 0
        check("negative-control probe fails as intended", ok,
              "PROBE COMPILED -- the gap it documents may have closed" if not ok
              else "exit=%d" % r.returncode)

        # Pairing requirement: a probe that fails because its import does not resolve says nothing
        # about the theorem it is meant to refute.  The positive control uses the same imports and
        # a provable statement, so it can only fail if the library itself is unavailable.
        pos = os.path.join(ROOT, "Probes", "Positive.lean")
        if os.path.exists(pos):
            pr = subprocess.run([lake, "env", "lean", os.path.join("Probes", "Positive.lean")],
                                cwd=ROOT, capture_output=True, env=env,
                                encoding="utf-8", errors="replace")
            pr.stdout = pr.stdout or ""
            pr.stderr = pr.stderr or ""
            check("positive control compiles", pr.returncode == 0,
                  (pr.stdout + pr.stderr).strip().split(chr(10))[0][:120]
                  if pr.returncode != 0 else "exit=0")
        else:
            check("positive control present", False, "Probes/Positive.lean missing")
else:
    check("negative-control probe present", False, "Probes/Negative.lean missing")

readme_path = os.path.join(ROOT, "README.md")
readme = read(readme_path) if os.path.exists(readme_path) else ""
m = re.search(r"(\d+) extra modules", readme)
if m:
    claimed = int(m.group(1))
    actual = len(lean_files) - len(UPSTREAM_SHA)
    check("README module count matches the tree", claimed == actual,
          "README says %d, tree has %d" % (claimed, actual))
else:
    check("README states a module count", False, "no 'N extra modules' phrase found")

print()
print("summary :: checks=%d failures=%d skipped=%d declarations=%d modules=%d"
      % (len(checks), len(failures), len(skips), len(decls), len(lean_files)))
if failures:
    print()
    for f in failures:
        print("  " + f)
    sys.exit(1)
if skips:
    print("state audit: OK, but %d check(s) SKIPPED -- this run verified less than a full run."
          % len(skips))
else:
    print("state audit: OK (all checks exercised)")
