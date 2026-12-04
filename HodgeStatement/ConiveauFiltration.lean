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

end HodgeStatement
