import HodgeStatement.VacuityAudit

open CategoryTheory TopologicalSpace CategoryTheory.Limits Opposite
open scoped HodgeStatement

namespace Probe

variable {X : TopCat.{0}}

-- re-establish the zero-ness with the composition form, which does have Additive instances
theorem freeZ_bot_isZero_comp_form :
    IsZero ((CochainComplex.singleFunctor (HodgeStatement.AbSheaf X) 0 ⋙ DerivedCategory.Q).obj
      (HodgeStatement.freeZ X (⊥ : Opens X))) := by
  haveI := HodgeStatement.abelianAbSheaf X
  haveI : HasDerivedCategory.{1} (HodgeStatement.AbSheaf X) :=
    HasDerivedCategory.standard (HodgeStatement.AbSheaf X)
  exact Functor.map_isZero (DerivedCategory.Q) sorry

end Probe