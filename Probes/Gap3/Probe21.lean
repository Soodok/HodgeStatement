import HodgeStatement.VacuityAudit
open CategoryTheory TopologicalSpace CategoryTheory.Limits Opposite
open scoped HodgeStatement
namespace Probe
variable {X : TopCat.{0}} (K : CochainComplex (HodgeStatement.AbSheaf X) ℤ) (k : ℤ)
example : IsZero ((DerivedCategory.singleFunctor (HodgeStatement.AbSheaf X) 0).obj
      (HodgeStatement.freeZ X (⊥ : Opens X))) := by
  haveI := HodgeStatement.abelianAbSheaf X
  haveI : HasDerivedCategory.{1} (HodgeStatement.AbSheaf X) :=
    HasDerivedCategory.standard (HodgeStatement.AbSheaf X)
  have hz : IsZero ((CochainComplex.singleFunctor (HodgeStatement.AbSheaf X) 0 ⋙
      DerivedCategory.Q).obj (HodgeStatement.freeZ X (⊥ : Opens X))) :=
    Functor.map_isZero _ (HodgeStatement.freeZ_bot_isZero (X := X))
  exact IsZero.of_iso hz ((DerivedCategory.singleFunctorIsoCompQ (HodgeStatement.AbSheaf X) 0).app _)
end Probe