import HodgeStatement.BettiCohomology
open CategoryTheory TopologicalSpace CategoryTheory.Limits Opposite
open scoped HodgeStatement
namespace Probe
variable {X : TopCat.{0}}
theorem zero_map (K : CochainComplex (HodgeStatement.AbSheaf X) ℤ) (k : ℤ) :
    Limits.IsZero ((DerivedCategory.singleFunctor (HodgeStatement.AbSheaf X) 0).obj
      (HodgeStatement.freeZ X (⊥ : Opens X))) := by
  haveI := HodgeStatement.abelianAbSheaf X
  haveI : HasDerivedCategory.{1} (HodgeStatement.AbSheaf X) :=
    HasDerivedCategory.standard (HodgeStatement.AbSheaf X)
  haveI : (DerivedCategory.singleFunctor (HodgeStatement.AbSheaf X) 0).Additive := inferInstance
  exact Functor.map_isZero _ sorry
end Probe