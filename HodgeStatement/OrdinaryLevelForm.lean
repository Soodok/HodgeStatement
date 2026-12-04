/-
Copyright (c) 2026 Soodok. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Soodok
-/
import HodgeStatement.LevelForm
import HodgeStatement.OrdinarySingleClass

/-!
# The ordinary conjecture with one witness for all classes

The ordinary conjecture, as stated, gives each Hodge class `α ∈ H^{2p}(X, ℚ)` its OWN closed set
`Z_α` of codimension `≥ p` away from which `α` vanishes.  A stronger statement would give a single
`Z` that works for every class at that index at once -- and this file shows the stronger statement
implies the original.

  `ordinaryHodgeConjectureLevelForm`
    `∀ X p, HasGeometricConiveau X (2p) p (coniveauLevel X (2p) p)`
  `ordinaryHodgeConjecture_of_levelForm`   level form ⟹ ordinary conjecture

## Why the strengthening direction is the provable one

`←` (level form ⟹ ordinary): every Hodge class at the ordinary index lies inside the level
(`mem_coniveauLevel_of_mem_component`, which is where `hasHodgeConiveau_span_singleton_iff_component`
is consumed), so the level's witness set serves every class.  This direction is a short argument.

`→` (ordinary ⟹ level form) is NOT available here, and the reason is structural rather than
technical: it would need geometric coniveau to be closed under suprema over subspaces with
*different* witness sets.  `ConiveauAsymmetry` proves closure only for a COMMON witness
(`hasGeometricConiveau_sup_of_common_witness`) and says explicitly why: two kernels with different
`Z`'s may meet in something too small.  So the level form is a genuine strengthening, and this file
proves only the direction that actually holds.

Consequence worth stating: the level form is not an equivalent restatement of the ordinary conjecture
the way `generalizedHodgeConjecture_iff_levelForm` is for the generalized one.  For the generalized
conjecture the level form IS equivalent, precisely because geometric coniveau is down-closed and that
suffices there.  At the ordinary index one needs a join across witnesses, and that is absent.

## What is not claimed

Not that the level form is strictly stronger as a theorem -- that would require exhibiting a variety
where no single `Z` serves all classes, i.e. a variety with two distinct Hodge summands, which this
port cannot exhibit.  What is claimed is exactly what is proved: the implication levelForm ⟹ ordinary,
and a documented reason why the converse is not derivable from the machinery here.
-/

namespace HodgeStatement

open CategoryTheory TopologicalSpace CategoryTheory.Limits
open scoped Topology HodgeStatement

/-- **Every Hodge class at the ordinary index lies in the level.**

`α` with `bettiToComplex α ∈ H^{p,p}` spans a line whose Hodge coniveau is `≥ p`
(`hasHodgeConiveau_span_singleton_iff_component`), and the level contains every subspace of coniveau
`≥ p` (`le_coniveauLevel`). -/
theorem mem_coniveauLevel_of_mem_hodgeComponent {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ)
    (α : BettiQ X.topCat (2 * p : ℕ))
    (hα : bettiToComplex X.topCat (2 * p : ℕ) α ∈ hodgeComponent X (2 * p) p p) :
    α ∈ coniveauLevel X (2 * p) p := by
  have hcon : HasHodgeConiveau X (2 * p) p (Submodule.span ℚ {α}) := by
    rw [hasHodgeConiveau_span_singleton_iff_component]
    exact hα
  exact le_coniveauLevel X (2 * p) p hcon (Submodule.subset_span (Set.mem_singleton α))

/-- **The ordinary conjecture with one witness set for all classes at that index.** -/
def ordinaryHodgeConjectureLevelForm : Prop :=
  ∀ {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ),
    HasGeometricConiveau X (2 * p) p (coniveauLevel X (2 * p) p)

/-- **The single-witness form implies the ordinary conjecture.**  Unpack the witness set of the level
once, and it serves every Hodge class at the index. -/
theorem ordinaryHodgeConjecture_of_levelForm
    (h : ordinaryHodgeConjectureLevelForm) : OrdinaryHodgeConjecture := by
  intro N d X p α hα
  obtain ⟨Z, hZ, hZX, hdim, hker⟩ := h X p
  exact ⟨Z, hZ, hZX, hdim, hker (mem_coniveauLevel_of_mem_hodgeComponent X p α hα)⟩

end HodgeStatement
