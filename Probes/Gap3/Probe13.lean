import HodgeStatement.BettiCohomology

open CategoryTheory TopologicalSpace CategoryTheory.Limits Opposite
open scoped HodgeStatement

namespace Probe

variable {X : TopCat.{0}} (S : HodgeStatement.AbSheaf X)

example : Limits.IsZero (0 : HodgeStatement.AbSheaf X) := Limits.isZero_zero _

example : (HodgeStatement.freeZ X (⊥ : Opens X) ⟶ (0 : HodgeStatement.AbSheaf X)) ≃
    (HodgeStatement.freeZ X (⊥ : Opens X) ⟶ S) :=
  Limits.isZero_zero (HodgeStatement.AbSheaf X) |>.homEquiv _

end Probe