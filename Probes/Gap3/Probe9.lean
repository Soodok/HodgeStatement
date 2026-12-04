import HodgeStatement.BettiCohomology

open CategoryTheory TopologicalSpace CategoryTheory.Limits Opposite
open scoped HodgeStatement

namespace Probe

universe u

variable {X : TopCat.{0}}
variable (S : HodgeStatement.AbSheaf X)

-- free-forget adjunction, whiskered on the RIGHT (i.e. composed on the left) by yoneda.obj ⊥
example : (Functor.whiskeringRight (Opens X)ᵒᵖ (Type u) AddCommGrpCat).obj AddCommGrpCat.free ⊣
    (Functor.whiskeringRight (Opens X)ᵒᵖ AddCommGrpCat (Type u)).obj (forget AddCommGrpCat) :=
  AddCommGrpCat.adj.whiskerRight (C := AddCommGrpCat) (D := Type u) (E := Type u) ((Opens X)ᵒᵖ)

end Probe