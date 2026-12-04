/-
Copyright (c) 2026 Soodok. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Soodok
-/
import HodgeStatement.VacuityAudit

/-!
# The empty-complement obligation, reduced to the canonical form

`ConiveauTrivial` names `empty_complement_restriction_is_zero` as the gap blocking the coniveau-zero
case: the restriction map out of `X.complOpen X.carrier` is zero.  This module takes the first real
step: `X.complOpen X.carrier` **is** the empty open, so the obligation is about the empty open and
nothing else.

That is worth proving rather than asserting because `complOpen` is defined as the set of points of
`X.topCat` not lying in `Z`; with `Z = X.carrier` that set is empty, but this is a set-membership
statement inside a subtype and the reduction was not free.

## What remains, exactly

`restriction_from_empty_is_zero_obligation`: the restriction map out of `⊥ : Opens X` is zero.  This is
the whole remaining gap: `bettiQRestrict` is `singleFunctor.map (freeZMap h) ≫ ·`, so the zero would
have to come from `freeZ X ⊥` being a zero object.

**An earlier version of this file gave a wrong reason for believing it.**  It said the free abelian
sheaf on the empty open has "no generators".  That is false at the presheaf level: `freeZ X ⊥` is
`presheafToSheaf (yoneda.obj ⊥ ⋙ AddCommGrpCat.free)`, and `yoneda.obj ⊥` has a section over `⊥`
itself -- `Hom(⊥, ⊥)` contains the identity.  So the generating presheaf is *not* empty; it has one
generator living at the empty open.  Recording this correction matters because the wrong reason made
the gap look like bookkeeping when it is not.

What is actually true: `Hom(V, ⊥)` is inhabited only when `V ≤ ⊥`, so at every *other* open the
presheaf is empty, and the sheaf condition over the empty cover of `⊥` is what would have to force the
value at `⊥` to be trivial.  That is a statement about a sheafification limit this port does not
develop, and it is not settled here.

**Not proved, not claimed:** that the obligation holds.  The honest status is a sharp statement plus
a corrected reason to think it is true.
-/

namespace HodgeStatement

open CategoryTheory TopologicalSpace
open scoped Topology HodgeStatement

/-! Expose the declarations: without this the module compiles but exports nothing. -/


/-- The complement of the whole variety is the empty open.  This turns
`empty_complement_restriction_is_zero` into a statement about `⊥ : Opens X`. -/
theorem complOpen_carrier_eq_bot {N d : ℕ} (X : SmoothProjectiveVariety N d) :
    X.complOpen X.carrier X.isClosed_zariski = (⊥ : Opens X.topCat) := by
  ext x
  simp [SmoothProjectiveVariety.complOpen]

/-- **The remaining gap, in canonical form**: the restriction map out of the empty open is zero. -/
def restriction_from_empty_is_zero_obligation : Prop :=
  ∀ {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℤ),
    bettiQRestrict X.topCat (⊥ : Opens X.topCat) k = 0

/-- The original obligation follows from the canonical one, since the two openings are equal. -/
theorem empty_complement_restriction_of_empty_restriction
    (h : restriction_from_empty_is_zero_obligation) :
    empty_complement_restriction_is_zero := by
  intro N d X k
  rw [complOpen_carrier_eq_bot X]
  exact h X k

end HodgeStatement
