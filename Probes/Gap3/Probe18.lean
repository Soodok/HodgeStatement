import HodgeStatement.BettiCohomology
open CategoryTheory TopologicalSpace CategoryTheory.Limits Opposite
open scoped HodgeStatement
namespace Probe
variable {X : TopCat.{0}}
theorem subsingleton_hom_of_isZero {C : Type*} [Category C] {X Y : C} (h : IsZero X) :
    Subsingleton (X ⟶ Y) := by
  obtain ⟨u⟩ := h.unique_to Y
  exact ⟨fun a b => congrArg (fun f : X ⟶ Y => (u.equiv f).1) rfl |>.trans (u.uniq a b).symm⟩
end Probe