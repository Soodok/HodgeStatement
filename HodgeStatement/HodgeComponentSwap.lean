/-
Copyright (c) 2026 Soodok. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Soodok
-/
import HodgeStatement.HodgeComponentBasic

/-!
# The `p`/`q` swap symmetry of the Hodge components

`hodgeComponent X k p q` is `F^p ⊓ conjSubmodule (F^q)`.  Swapping `p` and `q` and conjugating
gives it back:

  `hodgeComponent_swap : hodgeComponent X k p q = conjSubmodule (hodgeComponent X k q p)`

This is the identity that makes `H^{p,q}` and `H^{q,p}` conjugate halves of one piece -- the
reason complex conjugation is an involution on the Hodge decomposition rather than an independent
operation.  It is also what `SpanSingleton` and `OrdinarySingleClass` implicitly rely on when they
write one component and use the other.

## Where the proof needs `conjSubmodule` to distribute over `⊓`

`map` on submodules does **not** distribute over intersection in general: for `f : M →ₗ N`, the
inclusion `(p ⊓ q).map f ≤ p.map f ⊓ q.map f` is strict unless `f` is injective.  `bettiConj` is an
equiv, so it is injective, and `Submodule.map_inf` applies.  The proof below records that use rather
than hiding it in a blanket `simp`: `conjSubmodule_map_inf` is stated separately because it is the
only place where injectivity of conjugation is consumed.

## Not claimed

Nothing here is new mathematics about varieties.  It is the lattice-level bookkeeping that a reader
of the statement expects to hold and that the port had not written down: the definitions existed,
their symmetry did not.
-/

namespace HodgeStatement

open CategoryTheory TopologicalSpace
open scoped Topology HodgeStatement

/-! ### 1. Conjugation commutes with intersection -/

/-- `conjSubmodule` distributes over `⊓`.

This is where injectivity of `bettiConj` is used; without it the two sides differ by the usual
set-image strictness. -/
theorem conjSubmodule_map_inf {X : TopCat.{0}} {k : ℤ}
    (W₁ W₂ : Submodule ℂ (BettiC X k)) :
    conjSubmodule (W₁ ⊓ W₂) = conjSubmodule W₁ ⊓ conjSubmodule W₂ := by
  simp [conjSubmodule, Submodule.map_inf _ (bettiConj X k).injective]

/-! ### 2. The swap identity -/

/-- **`H^{p,q}` is the complex conjugate of `H^{q,p}`.** -/
theorem hodgeComponent_swap {N d : ℕ} (X : SmoothProjectiveVariety N d) (k p q : ℕ) :
    hodgeComponent X k p q = conjSubmodule (hodgeComponent X k q p) := by
  unfold hodgeComponent
  rw [conjSubmodule_map_inf, conjSubmodule_conjSubmodule]
  exact inf_comm _ _

/-- Swapping twice returns the original component: the symmetry is an involution, not merely a
shift. -/
theorem hodgeComponent_swap_swap {N d : ℕ} (X : SmoothProjectiveVariety N d) (k p q : ℕ) :
    conjSubmodule (conjSubmodule (hodgeComponent X k p q)) = hodgeComponent X k p q :=
  conjSubmodule_conjSubmodule _

/-- A class lies in `H^{p,q}` iff its conjugate lies in `H^{q,p}` -- the point of the swap identity
in the form the conjecture uses it. -/
theorem mem_hodgeComponent_swap_iff {N d : ℕ} (X : SmoothProjectiveVariety N d) (k p q : ℕ)
    (x : BettiC X.topCat (k : ℤ)) :
    x ∈ hodgeComponent X k p q ↔ bettiConj X.topCat (k : ℤ) x ∈ hodgeComponent X k q p := by
  rw [hodgeComponent_swap]
  exact mem_conjSubmodule_iff

end HodgeStatement
