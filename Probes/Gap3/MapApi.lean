import HodgeStatement.BettiCohomology

open CategoryTheory TopologicalSpace CategoryTheory.Limits
open scoped HodgeStatement

namespace Probe

#check @Opens.grothendieckTopology
#check @Opens.mem_grothendieckTopology
#check @CategoryTheory.sheafToPresheaf
#check @CategoryTheory.presheafToSheaf
#check @CategoryTheory.Adjunction.homEquiv
#check @CategoryTheory.Adjunction.unit
#check @AddCommGrpCat.free
#check @AddCommGrpCat.forget
#check @CategoryTheory.Adjunction.whiskerLeft
#check @CategoryTheory.Adjunction.whiskerRight
#check @CategoryTheory.Adjunction.comp
#check @CategoryTheory.yonedaEquiv
#check @CategoryTheory.IsZero.isoZero
#check @CategoryTheory.IsZero.of_iso
#check @CategoryTheory.Functor.map_isZero
#check @CategoryTheory.IsInitial
#check @CategoryTheory.IsTerminal
#check @DerivedCategory.singleFunctor
#check @DerivedCategory.Q
#check @CochainComplex.singleFunctor_map_eq_zero
#check @DerivedCategory.Q_map_eq_zero

end Probe