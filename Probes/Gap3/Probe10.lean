import HodgeStatement.BettiCohomology

open CategoryTheory TopologicalSpace CategoryTheory.Limits Opposite
open scoped HodgeStatement

namespace Probe

variable {X : TopCat.{0}}

-- figure out the universe of forget AddCommGrpCat as it resolves here
#check @forget AddCommGrpCat
#check ((forget AddCommGrpCat) : AddCommGrpCat.{0} ⥤ Type 0)
#check (AbSheaf X)
#check (HodgeStatement.AbSheaf X).obj

end Probe