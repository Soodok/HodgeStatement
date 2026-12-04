import HodgeStatement.Faithful

/-!
# Positive control for `Probes/Negative.lean`

`Probes/Negative` is required to fail. But *why* it fails matters: if it fails because the import
does not resolve, the check proves nothing about the theorem it is supposed to refute. This file
is the pairing — same imports, a theorem that **is** provable. `scripts/audit.py` requires this one
to compile and the other one not to. If both fail, the library is not built and neither result is
meaningful; if both compile, the gap `Probes/Negative` documents has closed.
-/

namespace Probes.Positive

open HodgeStatement

/-- Provable, with the same imports `Probes/Negative.lean` uses. -/
example : (0 : ℤ) = 0 := rfl

/-- Provable, and it actually uses the library: `complexify ⊥ = ⊥`. -/
example {N d k : ℕ} (X : SmoothProjectiveVariety N d) :
    complexify (X := X.topCat) (k := (k : ℤ)) (⊥ : Submodule ℚ (BettiQ X.topCat k)) = ⊥ :=
  complexify_bot X

end Probes.Positive