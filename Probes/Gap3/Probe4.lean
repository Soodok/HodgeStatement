import HodgeStatement.BettiCohomology

open CategoryTheory TopologicalSpace CategoryTheory.Limits Opposite
open scoped HodgeStatement

namespace Probe

variable {X : TopCat.{0}} (S : HodgeStatement.AbSheaf X)

#check @Presheaf.IsSheaf
#check (S.obj ⋙ CategoryTheory.forget AddCommGrpCat)
#check (S.2)
#check @CategoryTheory.Presheaf.isSheaf_comp_of_isSheaf

end Probe