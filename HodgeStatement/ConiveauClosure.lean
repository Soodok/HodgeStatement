/-
Copyright (c) 2026 Soodok. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Soodok
-/
import HodgeStatement.ConiveauLattice

/-!
# Complexification commutes with arbitrary suprema

`ConiveauLattice` proves `complexify (H₁ ⊔ H₂) = complexify H₁ ⊔ complexify H₂`, i.e. the binary
case.  The conjecture's bookkeeping, however, needs the **arbitrary** case: to say "`H` has Hodge
coniveau `≥ c`" one quantifies over `p : Fin (k+1)`, and to build the *maximal* such `H` (the
`c`-th step of Grothendieck's coniveau filtration) one takes the supremum of a whole family of
admissible subspaces, not two.

So this file proves

  `complexify_iSup : complexify (⨆ i, H i) = ⨆ i, complexify (H i)`

for an index type of any size, with two corollaries (`complexify_iSup₂` for the shape the conjecture
itself uses, and `complexify_sSup` for a set-indexed supremum).

## Why the binary proof does not generalise blindly

The binary proof uses `Submodule.coe_sup`, which says the coercion of a **binary** join is the
pointwise *sum* `↑H₁ + ↑H₂` -- not the union.  For an arbitrary family the analogous fact is
`Submodule.iSup_eq_span`: the coercion of `⨆ i, H i` is the ℚ-span of the **union** of the coercions.
That changes the shape of the argument: instead of splitting one element as a sum of two, one has to
run a `span_induction` over the union, which is what `span_image_span` below does.

## The bridge that carries the argument

`span_image_span`: the ℂ-span of the image of the ℚ-span of `S` is the ℂ-span of the image of `S`.
The `≤` direction is the one with content, because the ℚ-scalars inside `Submodule.span ℚ S` have to
be turned into ℂ-scalars -- that step is `Submodule.smul_mem _ (algebraMap ℚ ℂ r)`.
-/

namespace HodgeStatement

open CategoryTheory TopologicalSpace CategoryTheory.Limits

/-- **The ℂ-span of the image of a ℚ-span is the ℂ-span of the image.**

`≤`: take an element of the left-hand span, i.e. `bettiToComplex x` with `x` a finite ℚ-combination
of elements of `S`; induct on that combination.  The scalar step is where ℚ-coefficients become
ℂ-coefficients, via `algebraMap ℚ ℂ`.
`≥`: `S ⊆ span ℚ S ≤ span ℂ (image)`, and `bettiToComplex` is monotone. -/
lemma span_image_span {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
    (S : Set (BettiQ X.topCat k)) :
    Submodule.span ℂ ((bettiToComplex X.topCat (k : ℤ)) ''
      ((Submodule.span ℚ S : Submodule ℚ (BettiQ X.topCat k)) : Set (BettiQ X.topCat k)))
      = Submodule.span ℂ ((bettiToComplex X.topCat (k : ℤ)) '' S) := by
  set T : Set (BettiC X.topCat (k : ℤ)) :=
    (bettiToComplex X.topCat (k : ℤ)) '' S with hT
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, hy, rfl⟩
    refine Submodule.span_induction (p := fun z _ =>
      bettiToComplex X.topCat (k : ℤ) z ∈ Submodule.span ℂ T) ?_ ?_ ?_ ?_ hy
    · intro z hz
      exact Submodule.subset_span ⟨z, hz, rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ih₁ ih₂
      rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
    · intro r z _ ih
      rw [map_smul]
      exact Submodule.smul_mem _ (algebraMap ℚ ℂ r) ih
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, hz, rfl⟩
    exact Submodule.subset_span ⟨z, Submodule.subset_span hz, rfl⟩

/-- **Complexification commutes with suprema of any size.**

This is the general form of `complexify_sup`.  The binary case splits an element of `H₁ ⊔ H₂` into
`a + b`; here the coercion is a ℚ-span of a union, and the argument has to induct over that span
(`span_image_span`), so the two proofs are genuinely different.

Immediate use: `HasHodgeConiveau` quantifies over `p : Fin (k+1)`, and taking suprema over families
of admissible subspaces (rather than pairs) is what a coniveau *filtration* requires. -/
theorem complexify_iSup {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
    {ι : Type*} (H : ι → Submodule ℚ (BettiQ X.topCat k)) :
    complexify (⨆ i, H i) = ⨆ i, complexify (H i) := by
  have hspan : (⨆ i, H i) = Submodule.span ℚ (⋃ i, (H i : Set (BettiQ X.topCat k))) :=
    Submodule.iSup_eq_span H
  simp only [complexify, hspan]
  rw [span_image_span, Set.image_iUnion, Submodule.span_iUnion]

/-- The two-index shape the conjectures use: `⨆ (p : Fin (k+1)), f p`. -/
theorem complexify_iSup₂ {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
    {ι : Type*} {κ : ι → Type*} (H : ∀ i, κ i → Submodule ℚ (BettiQ X.topCat k)) :
    complexify (⨆ (i : ι) (j : κ i), H i j) = ⨆ (i : ι) (j : κ i), complexify (H i j) := by
  rw [complexify_iSup (H := fun i => ⨆ j, H i j)]
  exact iSup_congr fun i => complexify_iSup (H := H i)

/-- Set-indexed form, for the supremum over *all* admissible subspaces at once. -/
theorem complexify_sSup {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
    (S : Set (Submodule ℚ (BettiQ X.topCat k))) :
    complexify (sSup S) = ⨆ (P : S), complexify (P : Submodule ℚ (BettiQ X.topCat k)) := by
  rw [sSup_eq_iSup']
  exact complexify_iSup (H := fun (P : S) => (P : Submodule ℚ (BettiQ X.topCat k)))

end HodgeStatement
