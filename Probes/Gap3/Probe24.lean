import HodgeStatement.VacuityAudit
open CategoryTheory TopologicalSpace CategoryTheory.Limits Opposite
open scoped HodgeStatement
namespace Probe
variable {X : TopCat.{0}}
example : HasDerivedCategory.{1} (HodgeStatement.AbSheaf X) := inferInstance
example : HasAbelianCategory := by infer_instance
end Probe