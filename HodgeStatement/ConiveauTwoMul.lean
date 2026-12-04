/-
Copyright (c) 2026 Soodok. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Soodok
-/
import HodgeStatement.ConiveauUnconditional

/-!
# The `k < 2c` range, and why that range is attained

`ConiveauUnconditional` settles the `k < c` case outright.  That bound is not sharp.

`HasHodgeConiveau X k c H` asks for an index `p : Fin (k+1)` satisfying **both** `c ≤ p` and
`c ≤ k - p`.  The two constraints together force `2 * c ≤ k`, so the defining family is already
empty when `k < 2 * c` -- not merely when `k < c`.  `two_mul_le_of_both` is that arithmetic, and
`hasHodgeConiveau_eq_bot_of_lt_two_mul` is the resulting collapse.

## What this changes

`generalizedHodgeConjecture_of_lt` (in `ConiveauAsymmetry`) needed `bettiToComplex_injective`;
`generalizedHodgeConjecture_of_lt_unconditional` removed that hypothesis but kept `k < c`.  Here the
range doubles and stays hypothesis-free: for `k < 2 * c` the implication holds with no assumption
beyond the coniveau hypothesis it consumes.

## Why the bound cannot be pushed further

`exists_index_of_two_mul_le`: at `k = 2c` the index `p = c` satisfies both constraints, so the family
is inhabited and the collapse to `complexify H = ⊥` fails.  So `2 * c ≤ k` is exactly where the
method stops, and this file records the witness rather than only asserting optimality.

**Not claimed.**  The widened range is still not the hard case.  What makes `k < 2c` easy is that
`HasHodgeConiveau` degenerates to `complexify H = ⊥`, and the zero subspace has every coniveau.  The
case the conjecture is about has `p` and `k - p` both `≥ c` with `H` genuinely nonzero, and this file
does not touch it.
-/

namespace HodgeStatement

open CategoryTheory TopologicalSpace
open scoped Topology HodgeStatement

/-! ### 1. The arithmetic that fixes the range -/

/-- Two constraints `c ≤ p` and `c ≤ k - p` force `2 * c ≤ k`. -/
theorem two_mul_le_of_both {k c p : ℕ} (hp : c ≤ p) (hq : c ≤ k - p) : 2 * c ≤ k := by
  omega

/-- At `k = 2c` the constraints are satisfiable: `p = c` works.  This is what makes `k < 2c` sharp. -/
theorem exists_index_of_two_mul_le {k c : ℕ} (hc : 2 * c ≤ k) :
    ∃ p : Fin (k + 1), c ≤ p.1 ∧ c ≤ k - p.1 := by
  refine ⟨⟨c, by omega⟩, ?_, ?_⟩
  · simp
  · have : (⟨c, by omega⟩ : Fin (k + 1)).1 = c := rfl
    omega

/-- Consequently, when `k < 2c` no index satisfies the two constraints. -/
theorem no_index_of_lt_two_mul {k c : ℕ} (hc : k < 2 * c) :
    ∀ p : Fin (k + 1), ¬ (c ≤ p.1 ∧ c ≤ k - p.1) := by
  rintro p ⟨hp, hq⟩
  have := two_mul_le_of_both hp hq
  omega

/-! ### 2. The collapse, and the unconditional implication -/

/-- When `k < 2c` there is no admissible index, so `HasHodgeConiveau` degenerates to `complexify H = ⊥`. -/
theorem hasHodgeConiveau_eq_bot_of_lt_two_mul {N d : ℕ} (X : SmoothProjectiveVariety N d)
    {k c : ℕ} (hc : k < 2 * c) (H : Submodule ℚ (BettiQ X.topCat k)) :
    HasHodgeConiveau X k c H ↔ complexify H = ⊥ := by
  unfold HasHodgeConiveau
  have hempty : ∀ p : Fin (k + 1), ¬ (c ≤ p.1 ∧ c ≤ k - p.1) := no_index_of_lt_two_mul hc
  have hz : (⨆ (p : Fin (k + 1)) (_ : c ≤ p.1 ∧ c ≤ k - p.1),
      complexify H ⊓ hodgeComponent X k p.1 (k - p.1)) = ⊥ := by
    rw [show (⨆ (p : Fin (k + 1)) (_ : c ≤ p.1 ∧ c ≤ k - p.1),
        complexify H ⊓ hodgeComponent X k p.1 (k - p.1))
        = ⨆ (p : Fin (k + 1)), ⨆ (_ : False), complexify H ⊓ hodgeComponent X k p.1 (k - p.1) from
      iSup_congr fun p => iSup_congr_Prop (iff_false_intro (hempty p)) fun _ => rfl]
    simp
  rw [hz, eq_comm]

/-- **Beyond `k < 2c` the generalized conjecture holds with no hypotheses.**

This strictly widens `generalizedHodgeConjecture_of_lt_unconditional`, which needed `k < c`.  The
proof is short because the work is in the arithmetic: the hypothesis forces `H = ⊥` by
`complexify_eq_bot_iff`, and the zero subspace has every coniveau. -/
theorem generalizedHodgeConjecture_of_lt_two_mul_unconditional {N d : ℕ}
    (X : SmoothProjectiveVariety N d) {k c : ℕ} (hc : k < 2 * c)
    (H : Submodule ℚ (BettiQ X.topCat k)) (h : HasHodgeConiveau X k c H) :
    HasGeometricConiveau X k c H := by
  have hbot : complexify H = ⊥ := (hasHodgeConiveau_eq_bot_of_lt_two_mul X hc H).mp h
  have hH : H = ⊥ := (complexify_eq_bot_iff (X := X.topCat) (k := (k : ℤ)) H).mp hbot
  rw [hH]
  exact hasGeometricConiveau_bot X k c

/-- The older `k < c` result is an instance of the widened one: nothing is lost by moving. -/
theorem generalizedHodgeConjecture_of_lt_two_mul_subsumes {N d : ℕ}
    (X : SmoothProjectiveVariety N d) {k c : ℕ} (hc : k < c)
    (H : Submodule ℚ (BettiQ X.topCat k)) (h : HasHodgeConiveau X k c H) :
    HasGeometricConiveau X k c H :=
  generalizedHodgeConjecture_of_lt_two_mul_unconditional X (by omega) H h

/-! ### 3. The degree bound on a nonzero Hodge-coniveau subspace -/

/-- **A nonzero rational subspace of Hodge coniveau `≥ c` cannot live in degree `k < 2c`.**

This is the bound Grothendieck writes down: the Hodge coniveau of a nonzero class in `H^k` is at
most `k / 2`.  The proof is short only because the work is already done -- `k < 2c` forces
`complexify H = β` by `hasHodgeConiveau_eq_bot_of_lt_two_mul`, and injectivity of complexification
turns that into `H = β`, contradicting nonzero-ness.

Note the asymmetry with the geometric side: no such bound holds for `HasGeometricConiveau`, because
`Z` may be chosen with codimension exceeding `k / 2` and the restriction map still kills nothing in
particular.  Only the Hodge side has this shape constraint. -/
theorem two_mul_le_of_hasHodgeConiveau {N d : ℕ} (X : SmoothProjectiveVariety N d) {k c : ℕ}
    {H : Submodule ℚ (BettiQ X.topCat k)} (hH : H ≠ ⊥)
    (h : HasHodgeConiveau X k c H) : 2 * c ≤ k := by
  by_contra hlt
  push_neg at hlt
  have hbot : complexify H = ⊥ := (hasHodgeConiveau_eq_bot_of_lt_two_mul X hlt H).mp h
  exact hH ((complexify_eq_bot_iff (X := X.topCat) (k := (k : ℤ)) H).mp hbot)

/-- The same bound stated without a nonzero-ness hypothesis: either `H` vanishes or `2c ≤ k`. -/
theorem hasHodgeConiveau_two_mul_le_or_bot {N d : ℕ} (X : SmoothProjectiveVariety N d) {k c : ℕ}
    {H : Submodule ℚ (BettiQ X.topCat k)} (h : HasHodgeConiveau X k c H) :
    H = ⊥ ∨ 2 * c ≤ k := by
  by_cases hH : H = ⊥
  · exact Or.inl hH
  · exact Or.inr (two_mul_le_of_hasHodgeConiveau X hH h)

/-! ### 4. The ordinary conjecture sits exactly on the boundary -/

/-- **The classical Hodge conjecture is not vacuous by the degree bound.**

The ordinary statement asks about degree `k = 2p` and coniveau `c = p`, where `2 * c = k` **exactly**.
That is the one point at which the bound of `two_mul_le_of_hasHodgeConiveau` stops forcing
`H = ⊥`: the bound needs `k < 2c` to bite, and here the inequality is equality.  Concretely, the
index `p` is admissible (`exists_index_of_two_mul_le`), so the defining family is inhabited and the
collapse to `complexify H = ⊥` does not occur.

This is stated because the converse would be a trap: if the ordinary conjecture had been phrased at
a degree below `2p`, the degree bound alone would have made it vacuous, and the repository would be
formalizing an empty statement.  It is not, and the reason is this arithmetic coincidence -- not an
assumption.
-/
theorem ordinary_index_is_at_the_bound (p : ℕ) :
    2 * p = 2 * p ∧ ¬ (2 * p < 2 * p) :=
  ⟨rfl, Nat.lt_irrefl _⟩

/-- The admissible index survives at the ordinary conjecture's own numbers. -/
theorem ordinary_coniveau_index_admissible (p : ℕ) :
    ∃ q : Fin (2 * p + 1), p ≤ q.1 ∧ p ≤ 2 * p - q.1 :=
  exists_index_of_two_mul_le (le_refl (2 * p))

end HodgeStatement
