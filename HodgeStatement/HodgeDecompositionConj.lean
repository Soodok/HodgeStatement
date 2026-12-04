/-
Copyright (c) 2026 Soodok. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Soodok
-/
import HodgeStatement.HodgeComponentSwap

/-!
# The Hodge decomposition family is conjugation-invariant

`HodgeComponentSwap` proves the pairwise symmetry `H^{p,q} = $̅{H^{q,p}}$`.  This file lifts it
from one component to the **whole family**: the supremum that the conjectures use to say "`H` is
spanned by its `(p, k-p)` pieces" is stable under complex conjugation.

  `conj_hodgePart : $̅{(⨆ p, H_ℂ ⊓ H^{p,k-p})}$ = ⨆ p, H_ℂ ⊓ H^{p,k-p}`

Why this is not a formality: the sup is taken over `p : Fin (k+1)`, and conjugation sends the
`p`-th summand to the `(k - p)`-th one.  The sum is therefore *not* pointwise fixed -- it is fixed
only after reindexing by `Fin.rev`, which is where the content lies.  `conj_summand` is the pointwise
statement with the reindexing made explicit, and `conj_iSup` supplies the commute-with-⊔ that lets
one lift to the other.

## What it is for

`IsHodgeSubstructure` and `HasHodgeConiveau` are both defined as equalities involving one of these
sups.  A reader expects conjugation to act on a Hodge decomposition without changing which pieces
exist; that is what makes `hodgeComponent` a decomposition rather than an arbitrary pair of
subspaces.  Until this file, that expectation was unstated.

## Not claimed

This does not say that conjugation fixes each `H^{p,q}` -- it does not, and `conj_hodgeComponent`
says exactly the opposite.  What is invariant is the *family* and hence the sum.
-/

namespace HodgeStatement

open CategoryTheory TopologicalSpace
open scoped Topology HodgeStatement

/-! ### 1. Conjugation commutes with arbitrary suprema -/

/-- `conjSubmodule` commutes with `⨆`.  Unlike intersection, this needs no injectivity: `map`
distributes over `iSup` unconditionally. -/
theorem conjSubmodule_iSup {X : TopCat.{0}} {k : ℤ} {ι : Sort*}
    (W : ι → Submodule ℂ (BettiC X k)) :
    conjSubmodule (⨆ i, W i) = ⨆ i, conjSubmodule (W i) := by
  simp [conjSubmodule, Submodule.map_iSup]

/-! ### 2. Conjugation swaps the two indices of a component -/

/-- `$̅{H^{q,p}}$ = H^{p,q}` in the direction this file needs. -/
theorem conjSubmodule_hodgeComponent {N d : ℕ} (X : SmoothProjectiveVariety N d) (k p q : ℕ) :
    conjSubmodule (hodgeComponent X k p q) = hodgeComponent X k q p := by
  rw [hodgeComponent_swap, conjSubmodule_conjSubmodule]

/-! ### 3. The `(p, k-p)` summand, and where conjugation sends it -/

/-- The `p`-th summand of the Hodge decomposition, named so the reindexing can be stated. -/
noncomputable def hodgeSummand {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat k)) (p : Fin (k + 1)) :
    Submodule ℂ (BettiC X.topCat (k : ℤ)) :=
  complexify H ⊓ hodgeComponent X k p.1 (k - p.1)

/-- **Conjugation sends the `p`-th summand to the `(k - p)`-th one.**

This is the pointwise statement the invariance of the sum rests on.  The reindexing `Fin.rev` is not
a convenience: `Fin.rev p` is the index whose value is `k - p`, and the proof needs
`k - (k - p) = p`, which holds because `p ≤ k`. -/
theorem conjSubmodule_hodgeSummand {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat k)) (p : Fin (k + 1)) :
    conjSubmodule (hodgeSummand X k H p) = hodgeSummand X k H (Fin.rev p) := by
  unfold hodgeSummand
  rw [conjSubmodule_map_inf, conjSubmodule_hodgeComponent, conjSubmodule_complexify]
  rw [show (Fin.rev p).1 = k - p.1 from by simp [Fin.rev]]
  congr 2
  omega

/-! ### 4. The family, and its invariance -/

/-- The supremum that says "`H` is spanned by its `(p, k-p)` pieces".  `hodgePart` is the same
submodule that `IsHodgeSubstructure` equates with `complexify H`. -/
noncomputable def hodgePart {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat k)) : Submodule ℂ (BettiC X.topCat (k : ℤ)) :=
  ⨆ p : Fin (k + 1), hodgeSummand X k H p

/-- **The Hodge decomposition family is invariant under complex conjugation.**

This is the lift of the pairwise swap to the whole sum.  Note the shape: the summands are permuted
by `Fin.rev`, not fixed individually, so the proof is `le_antisymm` with `iSup_le` on both sides
rather than an application of a single reindexing identity on the nose. -/
theorem conjSubmodule_hodgePart {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat k)) :
    conjSubmodule (hodgePart X k H) = hodgePart X k H := by
  unfold hodgePart
  rw [conjSubmodule_iSup]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun p => ?_
    rw [conjSubmodule_hodgeSummand]
    exact le_iSup (fun q => hodgeSummand X k H q) (Fin.rev p)
  · refine iSup_le fun p => ?_
    have hp : hodgeSummand X k H p = conjSubmodule (hodgeSummand X k H (Fin.rev p)) := by
      rw [conjSubmodule_hodgeSummand X k H (Fin.rev p), Fin.rev_rev]
    rw [hp]
    exact le_iSup (fun q => conjSubmodule (hodgeSummand X k H q)) (Fin.rev p)
/-- The conditional form is now a corollary of `HodgeStatement.conjSubmodule_complexify`
(`BettiCohomology.lean`), which needs no hypothesis: `H_ℂ` is conjugation-invariant for *every*
rational subspace.  Kept under this name because callers state the substructure hypothesis.

The hypothesis is genuinely unused.  A previous version of this file derived the invariance from
`IsHodgeSubstructure` via `conjSubmodule_hodgePart`; that derivation still works but proves a weaker
statement than what holds, which made the hypothesis look load-bearing when it is not. -/
theorem conjSubmodule_complexify_of_isHodgeSubstructure {N d : ℕ}
    (X : SmoothProjectiveVariety N d) (k : ℕ) {H : Submodule ℚ (BettiQ X.topCat k)}
    (_h : IsHodgeSubstructure X k H) :
    conjSubmodule (complexify H) = complexify H :=
  conjSubmodule_complexify H

/-! ### 5. The pieces pair up -/

/-- **The `(p,q)` piece inside `H_ℂ` is the conjugate of the `(q,p)` piece -- with no hypothesis.**

`hodgeComponent_swap` is the ambient statement; intersecting with `complexify H` and pushing the
conjugate through uses `conjSubmodule_map_inf` (which needs `bettiConj` injective) and
`conjSubmodule_hodgeComponent`, plus the invariance of `complexify H`.

A previous version of this docstring claimed that *without* `IsHodgeSubstructure` the two sides
differ, with the conjugated piece being `H_ℂ^c ⊓ H^{q,p}` rather than `H_ℂ ⊓ H^{q,p}`.  That was
wrong: `H_ℂ^c = H_ℂ` for every rational `H`, so the two sides agree with no hypothesis at all.  The
false claim is recorded rather than silently deleted, because it was in the file and a reader could
have believed it. -/
theorem conjSubmodule_complexify_inf_hodgeComponent' {N d : ℕ}
    (X : SmoothProjectiveVariety N d) (k : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat k)) (p q : ℕ) :
    conjSubmodule (complexify H ⊓ hodgeComponent X k p q)
      = complexify H ⊓ hodgeComponent X k q p := by
  rw [conjSubmodule_map_inf, conjSubmodule_hodgeComponent, conjSubmodule_complexify]

/-- The conditional form, kept for callers.  Its hypothesis is unused, by the theorem just above. -/
theorem conjSubmodule_complexify_inf_hodgeComponent {N d : ℕ}
    (X : SmoothProjectiveVariety N d) (k : ℕ)
    {H : Submodule ℚ (BettiQ X.topCat k)} (_hH : IsHodgeSubstructure X k H) (p q : ℕ) :
    conjSubmodule (complexify H ⊓ hodgeComponent X k p q)
      = complexify H ⊓ hodgeComponent X k q p :=
  conjSubmodule_complexify_inf_hodgeComponent' X k H p q

end HodgeStatement
