import HodgeStatement.BettiCohomology

open CategoryTheory TopologicalSpace CategoryTheory.Limits Opposite
open scoped HodgeStatement

namespace Probe

variable {X : TopCat.{0}}
variable (S : HodgeStatement.AbSheaf X)

-- whiskering the free-forget adjunction on the left by the yoneda presheaf
example : (yoneda.obj (⊥ : Opens X) ⋙ AddCommGrpCat.free) ⊣
    (yoneda.obj (⊥ : Opens X) ⋙ forget AddCommGrpCat) :=
  AddCommGrpCat.adj.whiskerRight ((Opens X)ᵒᵖ)

example : ((yoneda.obj (⊥ : Opens X) ⋙ AddCommGrpCat.free) ⟶ S.obj) ≃
    (yoneda.obj (⊥ : Opens X) ⟶ S.obj ⋙ forget AddCommGrpCat) :=
  (AddCommGrpCat.adj.whiskerRight ((Opens X)ᵒᵖ)).homEquiv _ _

end Probe