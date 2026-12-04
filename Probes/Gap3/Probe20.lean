import HodgeStatement.BettiCohomology
open CategoryTheory TopologicalSpace CategoryTheory.Limits Opposite
open scoped HodgeStatement
namespace Probe
variable {X : TopCat.{0}}
#check @DerivedCategory.singleFunctorIsoCompQ
#check @CochainComplex.singleFunctor
example : (CochainComplex.singleFunctor (HodgeStatement.AbSheaf X) 0).Additive := inferInstance
example : (DerivedCategory.Q (C := HodgeStatement.AbSheaf X)).Additive := inferInstance
end Probe