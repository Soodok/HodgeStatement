import HodgeStatement.VacuityAudit
open CategoryTheory TopologicalSpace CategoryTheory.Limits Opposite
open scoped HodgeStatement
namespace Probe
variable {X : TopCat.{0}}
theorem t1 : (DerivedCategory.singleFunctor (HodgeStatement.AbSheaf X) 0).Additive :=
  inferInstance
theorem t2 (f : HodgeStatement.freeZ X (⊥ : Opens X) ⟶ HodgeStatement.freeZ X (⊥ : Opens X)) :
    True := trivial
end Probe