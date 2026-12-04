import HodgeStatement.VacuityAudit

open CategoryTheory TopologicalSpace CategoryTheory.Limits Opposite
open scoped HodgeStatement

namespace Probe

variable {X : TopCat.{0}}

#check @Functor.map_isZero
#check @DerivedCategory.singleFunctor
#check @DerivedCategory.Q
#check @Limits.IsZero.unique_to

end Probe