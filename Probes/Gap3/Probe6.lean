import HodgeStatement.BettiCohomology

open CategoryTheory TopologicalSpace CategoryTheory.Limits Opposite
open scoped HodgeStatement

namespace Probe

variable {X : TopCat.{0}} (S : HodgeStatement.AbSheaf X)

example : (HodgeStatement.freeZ X (⊥ : Opens X) ⟶ S) ≃
    ((yoneda.obj (⊥ : Opens X) ⋙ AddCommGrpCat.free) ⟶ S.obj) :=
  (sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat).homEquiv _ _

example : ((yoneda.obj (⊥ : Opens X) ⋙ AddCommGrpCat.free) ⟶ S.obj) ≃
    (yoneda.obj (⊥ : Opens X) ⟶ S.obj ⋙ forget AddCommGrpCat) :=
  (AddCommGrpCat.adj.whiskerLeft ((Opens X)ᵒᵖ)).homEquiv _ _

example : (yoneda.obj (⊥ : Opens X) ⟶ S.obj ⋙ forget AddCommGrpCat) ≃
    ((S.obj ⋙ forget AddCommGrpCat).obj (op (⊥ : Opens X))) := by
  exact yonedaEquiv

end Probe