import HodgeStatement.BettiCohomology
open CategoryTheory TopologicalSpace CategoryTheory.Limits Opposite
open scoped HodgeStatement
namespace Probe
variable {X : TopCat.{0}}
example : (DerivedCategory.singleFunctor (HodgeStatement.AbSheaf X) 0).Additive := inferInstance
theorem subsingleton_hom_of_isZero {C : Type*} [Category C] {X Y : C} (h : IsZero X) :
    Subsingleton (X ⟶ Y) := by
  obtain ⟨u⟩ := h.unique_to Y
  exact u.subsingleton
end Probe