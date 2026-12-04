/-
Copyright (c) 2026 Soodok. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Soodok
-/
import HodgeStatement.SanityChecks
import HodgeStatement.HodgeComponentVanishing

/-!
# The semantic faithfulness obligation, stated as a first-class `Prop`

This file exists because of a gap in the repository's own accounting, not because of a gap in its
proofs.

## What the repository can and cannot claim

`Statement.lean` defines `hodgeFiltration` as `filtrationSubmodule (holDeRhamComparison X) k p`,
and `filtrationSubmodule` is

  `(range (stupidTruncIncl C.complex p)).comap (C.comparisonLinearMap k)`,

where `C.comparisonLinearMap k` is `hypercohomologyMap C.toComplex` post-composed.  The definition
reads `toComplex` and nothing else.  `ComplexComparison` (`BettiCohomology.lean:795`) has exactly
four fields -- `complex`, `smul`, `toComplex`, `toComplex_smul` -- and **none of them says that
`toComplex` is a quasi-isomorphism**.

Consequently the Lean development proves, with full rigour, that *some* filtration behaves as the
Hodge conjecture needs -- but the statement that this filtration *is the Hodge filtration*
(equivalently: that `iota_* : H^k(X,C) -> HH^k(X, Omega^bullet)` is an isomorphism) is not derived.
`EQUIVALENCE.md` section 5 discusses it, which is honest, but it is a paper argument, and the
repository's list of open gaps did not include it.

## Why this is not pedantry

`filtration_sharpness` below makes the dependency a theorem: `F^p = top` exactly when **every**
comparison image lands in the truncation's range.  So the filtration is genuinely determined by
the comparison morphism, and the Hodge-shaped theorems built on it (`hodgeComponent_swap`, the
conjugate-pair invariance, the degree bound) inherit that determination.  The sensible constraint
on `toComplex` is the holomorphic Poincare lemma -- exactly the obligation below.

## What this file does and does not do

It states the obligation as a first-class `Prop`, discharges the existing quasi-iso-conditional
theorems into `Prop -> theorem` form, and proves the sharpness theorem that shows the constraint is
load-bearing.  It does **not** prove the obligation: that needs the holomorphic Poincare lemma on a
complex manifold, Dolbeault resolution, and the K"ahler harmonic projection.  Mathlib has no
`ComplexManifold` file, no Hodge Laplacian, and no elliptic-operator theory, so this port cannot
get there without building that theory first.
-/

namespace HodgeStatement

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Topology HodgeStatement

/-! ### 1. The obligation -/

/-- **The de Rham comparison is a quasi-isomorphism.**

The holomorphic Poincare lemma, as a first-class gap rather than a hypothesis threaded through
individual theorems.  Assuming it turns `F^p` into the textbook Hodge filtration; without it `F^p`
is merely *some* filtration built from *some* comparison morphism.

Stated over the whole family of varieties, matching the shape of the other obligations here. -/
def deRhamComparison_quasiIso_obligation : Prop :=
  ∀ {N d : ℕ} (X : SmoothProjectiveVariety N d), QuasiIso (constToHolDeRham X)

/-- The same obligation under the name used in the entry point's ledger. -/
def hodgeFiltration_is_textbook_obligation : Prop :=
  deRhamComparison_quasiIso_obligation

/-! ### 2. It is not vacuous: assuming it makes the existing theorems fire -/

/-- **The obligation does work.**  Under it the previously conditional vanishing theorem becomes
unconditional, so this is a real hypothesis and not a decorative one. -/
theorem hodgeFiltration_eq_bot_of_obligation {N d : ℕ} (X : SmoothProjectiveVariety N d)
    (h : deRhamComparison_quasiIso_obligation) (k : ℕ) {p : ℕ} (hp : d < p) :
    hodgeFiltration X k p = ⊥ := by
  have : QuasiIso (constToHolDeRham X) := h X
  exact hodgeFiltration_eq_bot_of_gt_of_quasiIso X k hp

/-- It also discharges the hypothesis of the out-of-range component vanishing, which is what makes
the coniveau supremum finite. -/
theorem hodgeComponent_eq_bot_of_obligation {N d : ℕ} (X : SmoothProjectiveVariety N d)
    (h : deRhamComparison_quasiIso_obligation) (k p q : ℕ) (hp : d < p) :
    hodgeComponent X k p q = ⊥ := by
  have : QuasiIso (constToHolDeRham X) := h X
  exact hodgeComponent_eq_bot_of_gt X k hp

/-! ### 3. It is sharp: the filtration is determined by the comparison morphism -/

/-- **`F^p` is `top` exactly when every comparison image lands in the truncation's range.**

This is the theorem that turns "the definition depends on `toComplex`" from a remark into a fact.
It also explains why the obligation cannot be quietly dropped: if `toComplex` were the zero
morphism, every image would be `0`, hence in every range, hence `F^p = top` at every `p` -- and
the Hodge filtration would be indistinguishable from the indiscrete one. -/
theorem filtration_sharpness {X : TopCat.{0}} (C : ComplexComparison X) (k p : ℤ) :
    let _ : Module ℂ (Hypercohomology X C.complex k) := hypercohomologyModule ⊤ C.smul k
    let _ : Module ℂ (Hypercohomology X (stupidTrunc C.complex p) k) :=
      hypercohomologyModule ⊤ (C.stupidTruncSmul p) k
    filtrationSubmodule C k p = ⊤ ↔
      ∀ x : BettiC X k, C.comparisonLinearMap k x ∈
        LinearMap.range (C.stupidTruncInclLinearMap k p) := by
  let _ : Module ℂ (Hypercohomology X C.complex k) := hypercohomologyModule ⊤ C.smul k
  let _ : Module ℂ (Hypercohomology X (stupidTrunc C.complex p) k) :=
    hypercohomologyModule ⊤ (C.stupidTruncSmul p) k
  constructor
  · intro h x
    have hx : x ∈ filtrationSubmodule C k p := by rw [h]; trivial
    simpa [filtrationSubmodule, Submodule.mem_comap, LinearMap.mem_range] using hx
  · intro h
    rw [eq_top_iff]
    intro x _
    simpa [filtrationSubmodule, Submodule.mem_comap, LinearMap.mem_range] using h x

/-- A comparison morphism that is identically zero flattens the filtration to `top` everywhere.
This is the degenerate case the obligation rules out; stated separately so the sharpness claim has
a named witness. -/
theorem filtration_eq_top_of_comparison_zero {X : TopCat.{0}} (C : ComplexComparison X)
    (k p : ℤ) (hzero : ∀ x : BettiC X k, C.comparisonLinearMap k x = 0) :
    filtrationSubmodule C k p = ⊤ := by
  refine (filtration_sharpness C k p).mpr fun x => ?_
  rw [hzero x]
  exact Submodule.zero_mem _

end HodgeStatement
