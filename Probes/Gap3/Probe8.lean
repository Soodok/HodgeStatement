import HodgeStatement.BettiCohomology

open CategoryTheory TopologicalSpace CategoryTheory.Limits Opposite
open scoped HodgeStatement

namespace Probe

variable {X : TopCat.{0}}

#check AddCommGrpCat.adj.whiskerRight ((Opens X)ᵒᵖ)
#check @AddCommGrpCat.free
#check @CategoryTheory.forget AddCommGrpCat
#check (yoneda.obj (⊥ : Opens X) ⋙ AddCommGrpCat.free)

end Probe