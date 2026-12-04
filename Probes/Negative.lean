import HodgeStatement.Faithful

/-!
# Negative control: a statement that must NOT elaborate

This file is deliberately broken and is **not** in the build globs. `scripts/audit.py` compiles it
and requires a non-zero exit status. If it ever compiles, the check that caught a real gap --
`complexify ⊤ = ⊤` needs surjectivity of `ℚ → ℂ`, which this dependency cone does not provide --
has stopped working, and the corresponding obligation in `Faithful.lean` should be re-examined.

Do not "fix" this file.
-/

namespace Probes.Negative

open HodgeStatement

/-- Surjectivity of `ℚ → ℂ` would give this. Nothing here provides it, so the proof must fail. -/
example {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℤ) :
    complexify (⊤ : Submodule ℚ (BettiQ X.topCat k)) = ⊤ := by
  rw [complexify]
  simp

end Probes.Negative