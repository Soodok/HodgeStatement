/-
Copyright (c) 2026 Soodok. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Soodok
-/
import HodgeStatement.ConiveauFiltration
import HodgeStatement.Statement
import HodgeStatement.ConiveauAsymmetry

/-!
# The conjecture in level form

The Generalized Hodge Conjecture quantifies over *every* rational subspace `H` of Hodge coniveau
`≥ c`.  That is a quantifier over a set the statement never identifies.  `ConiveauFiltration`
supplies a canonical element of that set -- the greatest one, `coniveauLevel X k c` -- and this file
shows the conjecture can be stated with that single element instead, losing nothing:

  `generalizedHodgeConjectureLevelForm`
    `∀ X k c, HasGeometricConiveau X k c (coniveauLevel X k c)`

  `generalizedHodgeConjecture_iff_levelForm`
    `GeneralizedHodgeConjecture ↔ generalizedHodgeConjectureLevelForm`

## Why the two directions differ in difficulty, and what makes it work

`→` is immediate: the level is admissible (`coniveauLevel_isAdmissible`), so it is one of the
subspaces the conjecture quantifies over.

`←` is where the content is, and it is *not* formal: from `HasGeometricConiveau` of the level one
has to get it for an arbitrary admissible `H ≤ coniveauLevel`.  That step is downward closure of
geometric coniveau under passing to a subspace -- `hasGeometricConiveau_of_le`, where the witness
`Z` is reused and the only ingredient is `H ≤ ker → H' ≤ ker`.  Without downward closure the two
forms would NOT be equivalent, and this is exactly the asymmetry recorded in `ConiveauAsymmetry`:
geometric coniveau is DOWN-closed while Hodge coniveau is UP-closed.

## What this buys

A statement of the form `∀ H, admissible H → conclusion H` over an unidentified set becomes a
statement about one object per `(k, c)`.  Anything that wants to check the conjecture at a specific
level now has a canonical object to check: the level itself.  The quantifier is gone, and the finite
list of objects is `(X, k, c)`.

## What it does not buy

It does not prove anything new about the conjecture, and it does not compute `coniveauLevel` for any
variety.  It is a reformulation, and it is only honest if one is clear that the equivalence rests on
downward closure of geometric coniveau -- a proved theorem here (`hasGeometricConiveau_of_le`), not
an assumption of the reformulation.
-/

namespace HodgeStatement

open CategoryTheory TopologicalSpace CategoryTheory.Limits
open scoped Topology HodgeStatement

/-- **The Generalized Hodge Conjecture in level form.**  Instead of quantifying over every rational
subspace of Hodge coniveau `≥ c`, it asks only that the *greatest* such subspace have geometric
coniveau `≥ c`. -/
def generalizedHodgeConjectureLevelForm : Prop :=
  ∀ {N d : ℕ} (X : SmoothProjectiveVariety N d) (k c : ℕ),
    HasGeometricConiveau X k c (coniveauLevel X k c)

/-- **The two forms are equivalent.**

`→`: the level is admissible, so the original conjecture applies to it.
`←`: a general admissible `H` lies inside the level (`le_coniveauLevel`), and geometric coniveau
passes to subspaces (`hasGeometricConiveau_of_le`).

The second direction is the one that needs a theorem rather than a definition -- which is the point
of writing this down as an equivalence instead of as a corollary. -/
theorem generalizedHodgeConjecture_iff_levelForm :
    GeneralizedHodgeConjecture ↔ generalizedHodgeConjectureLevelForm := by
  constructor
  · intro hGHC N d X k c
    exact hGHC X k c (coniveauLevel X k c) (coniveauLevel_isAdmissible X k c)
  · intro hL N d X k c H hH
    exact hasGeometricConiveau_of_le (X := X) (le_coniveauLevel X k c hH) (hL X k c)

/-- The level form implies the original, stated on its own for callers who only want that direction. -/
theorem generalizedHodgeConjecture_of_levelForm
    (h : generalizedHodgeConjectureLevelForm) : GeneralizedHodgeConjecture :=
  generalizedHodgeConjecture_iff_levelForm.mpr h

/-- Conversely, the original conjecture immediately gives the level form. -/
theorem levelForm_of_generalizedHodgeConjecture
    (h : GeneralizedHodgeConjecture) : generalizedHodgeConjectureLevelForm :=
  generalizedHodgeConjecture_iff_levelForm.mp h

end HodgeStatement
