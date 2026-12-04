import HodgeStatement.BettiCohomology

open CategoryTheory TopologicalSpace CategoryTheory.Limits Opposite
open scoped HodgeStatement

namespace Probe

variable {X : TopCat.{0}}

#check @Limits.IsInitial.uniqueUpToIso
#check @Limits.IsInitial.to_eq
#check @Limits.IsTerminal.uniqueUpToIso
#check @Limits.IsZero.of_isInitial_and_isTerminal
#check @Limits.HasZeroMorphisms
#check HodgeStatement.abelianAbSheaf

end Probe