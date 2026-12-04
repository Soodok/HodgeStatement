/-
Copyright (c) 2026 Soodok. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Soodok
-/
import HodgeStatement.ConiveauTwoMul
import HodgeStatement.ConiveauClosure

/-!
# The coniveau filtration

`ConiveauClosure` proves that the family of subspaces of Hodge coniveau `≥ c` has a greatest
element.  This file turns that existence statement into an actual function of `c`, which is what
one means by a *filtration*:

  `coniveauLevel X k c`  the greatest `H ⊆ H^k(X, ℚ)` with Hodge coniveau `≥ c`

and proves the four properties a filtration needs:

  `coniveauLevel_isAdmissible`   the chosen `H` has coniveau `≥ c`
  `le_coniveauLevel`            every admissible `H` sits inside it (maximality)
  `coniveauLevel_antitone`      `c ≤ c' → coniveauLevel c' ≤ coniveauLevel c` (decreasing)
  `coniveauLevel_eq_bot_of_lt_two_mul`   `k < 2c →` the level is `⊥` (termination)

## What is deliberately not claimed

`coniveauLevel X k 0 = ⊤` is **not** provable here, and an earlier draft of this file tried to
prove it.  At `c = 0` the admissibility equation reads

  `H_ℂ = ⨆ p, H_ℂ ⊓ H^{p,k-p}`

and with `H = ⊤` that is the full Hodge decomposition `BettiC = ⨆ p, H^{p,k-p}`.  That equation is
exactly what the quasi-isomorphism obligation would supply; it is the sharpest open gap in this
repository.  So the attempted proof was not a technical failure, it was an attempt to prove the
missing theorem by accident.  It is recorded here because a reader who sees `F^0` mentioned in a
Hodge filtration will expect `F^0 = ⊤`, and the honest answer is: not from these hypotheses.

Also not claimed: that the levels are distinct for distinct `c`.  Everything here is about the
subspaces existing and being ordered as a filtration should be; nothing computes them.
-/

namespace HodgeStatement

open CategoryTheory TopologicalSpace CategoryTheory.Limits

/-- The greatest subspace of Hodge coniveau `≥ c` in degree `k`. -/
noncomputable def coniveauLevel {N d : ℕ} (X : SmoothProjectiveVariety N d) (k c : ℕ) :
    Submodule ℚ (BettiQ X.topCat k) :=
  Classical.choose (exists_maximal_hasHodgeConiveau X k c)

/-- The level chosen does have Hodge coniveau `≥ c`. -/
theorem coniveauLevel_isAdmissible {N d : ℕ} (X : SmoothProjectiveVariety N d) (k c : ℕ) :
    HasHodgeConiveau X k c (coniveauLevel X k c) :=
  (Classical.choose_spec (exists_maximal_hasHodgeConiveau X k c)).1

/-- **Maximality**: every subspace of coniveau `≥ c` lies inside the level. -/
theorem le_coniveauLevel {N d : ℕ} (X : SmoothProjectiveVariety N d) (k c : ℕ)
    {H : Submodule ℚ (BettiQ X.topCat k)} (hH : HasHodgeConiveau X k c H) :
    H ≤ coniveauLevel X k c :=
  (Classical.choose_spec (exists_maximal_hasHodgeConiveau X k c)).2 H hH

/-- **Monotonicity**: a stronger coniveau requirement cuts the level down. -/
theorem coniveauLevel_antitone {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
    {c c' : ℕ} (hcc : c ≤ c') : coniveauLevel X k c' ≤ coniveauLevel X k c := by
  refine le_coniveauLevel X k c ?_
  exact hasHodgeConiveau_antitone X hcc (coniveauLevel_isAdmissible X k c')

/-- **Termination**: in degree `k`, every level above `k / 2` is zero.

Reason: admissibility needs an index `p` with `c ≤ p` and `c ≤ k - p`, and those two add up to
`2c ≤ k`.  So the index family is empty and the admissibility equation forces `H_ℂ = ⊥`, whence
`H = ⊥` by injectivity of complexification (`complexify_eq_bot_iff`). -/
theorem coniveauLevel_eq_bot_of_lt_two_mul {N d : ℕ} (X : SmoothProjectiveVariety N d)
    {k c : ℕ} (hc : k < 2 * c) : coniveauLevel X k c = ⊥ := by
  have h : complexify (coniveauLevel X k c) =
      ⨆ (p : Fin (k + 1)) (_ : c ≤ p.1 ∧ c ≤ k - p.1),
        complexify (coniveauLevel X k c) ⊓ hodgeComponent X k p.1 (k - p.1) :=
    coniveauLevel_isAdmissible X k c
  have hbot : complexify (coniveauLevel X k c) = ⊥ := by
    refine le_antisymm ?_ bot_le
    rw [h]
    refine iSup_le fun p => iSup_le fun hp => ?_
    exact absurd hp (no_index_of_lt_two_mul hc p)
  exact (complexify_eq_bot_iff (coniveauLevel X k c)).mp hbot


/-! ### The level at `c = 0` is the greatest rational sub-Hodge structure -/

/-- **At `c = 0` the filtration level is the greatest rational sub-Hodge structure.**

`HasHodgeConiveau X k 0` is definitionally `IsHodgeSubstructure` (`hasHodgeConiveau_zero_iff`), so
maximality of the level at `c = 0` says exactly that every sub-Hodge structure of `H^k` sits inside
`coniveauLevel X k 0`.

Note what this does NOT give, and why it matters: it does not say the level is `⊤`.  Being the
greatest sub-Hodge structure is compatible with the ambient cohomology having components outside
every sub-Hodge structure; that would violate the full Hodge decomposition.  See the module
docstring above for why `coniveauLevel X k 0 = ⊤` is not derivable here. -/
theorem isHodgeSubstructure_le_coniveauLevel_zero {N d : ℕ} (X : SmoothProjectiveVariety N d)
    (k : ℕ) {H : Submodule ℚ (BettiQ X.topCat k)} (h : IsHodgeSubstructure X k H) :
    H ≤ coniveauLevel X k 0 := by
  refine le_coniveauLevel X k 0 ?_
  exact (hasHodgeConiveau_zero_iff X k H).mpr h

/-- The level at `c = 0` is itself a sub-Hodge structure. -/
theorem isHodgeSubstructure_coniveauLevel_zero {N d : ℕ} (X : SmoothProjectiveVariety N d)
    (k : ℕ) : IsHodgeSubstructure X k (coniveauLevel X k 0) :=
  (hasHodgeConiveau_zero_iff X k (coniveauLevel X k 0)).mp
    (coniveauLevel_isAdmissible X k 0)

/-- **There is a greatest rational sub-Hodge structure of `H^k`.**  It is the `c = 0` level: a
sub-Hodge structure (by the previous theorem) that contains every other one.

This is the `c = 0` case of `exists_maximal_hasHodgeConiveau`, made explicit because it names a
canonical object readers of the theory already care about. -/
theorem exists_greatest_subHodgeStructure {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ) :
    ∃ Hmax : Submodule ℚ (BettiQ X.topCat k),
      IsHodgeSubstructure X k Hmax ∧
        ∀ H : Submodule ℚ (BettiQ X.topCat k), IsHodgeSubstructure X k H → H ≤ Hmax :=
  ⟨coniveauLevel X k 0, isHodgeSubstructure_coniveauLevel_zero X k,
    fun _ h => isHodgeSubstructure_le_coniveauLevel_zero X k h⟩

end HodgeStatement