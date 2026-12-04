import HodgeStatement.BettiCohomology

open CategoryTheory TopologicalSpace CategoryTheory.Limits Opposite
open scoped HodgeStatement

namespace Probe

variable {X : TopCat.{0}}

#check @CategoryTheory.sheafificationAdjunction
#check @CategoryTheory.Adjunction.homEquiv
#check @CategoryTheory.yonedaEquiv
#check @AddCommGrpCat.adj
#check @CategoryTheory.Adjunction.whiskerRight
#check @CategoryTheory.Adjunction.ofNatIsoLeft
#check @CategoryTheory.Functor.associator
#check @CategoryTheory.Adjunction.comp
#check @CategoryTheory.Adjunction.leftAdjointOfNatIso

end Probe