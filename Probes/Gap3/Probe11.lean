import HodgeStatement.BettiCohomology

open CategoryTheory TopologicalSpace CategoryTheory.Limits Opposite
open scoped HodgeStatement

namespace Probe

variable {X : TopCat.{0}}

#check @CategoryTheory.IsInitial
#check @CategoryTheory.IsInitial.uniqueUpToIso
#check @CategoryTheory.zeroIsInitial
#check @CategoryTheory.IsZero.of_iso
#check @CategoryTheory.isZero_zero
#check @CategoryTheory.IsZero.isoZero
#check @CategoryTheory.IsInitial.of_iso
#check HodgeStatement.abelianAbSheaf
#check HodgeStatement.hasZeroObjectAbSheaf
#check @CategoryTheory.HasZeroMorphisms.zero
#check @CategoryTheory.Limits.zeroOfHasZeroObject

end Probe