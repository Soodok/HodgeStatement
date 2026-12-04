import Mathlib

open CategoryTheory TopologicalSpace
open CategoryTheory.Limits

namespace Probe

variable {X : TopCat.{0}} (S : AbSheaf X)

-- Goal: the section set of a sheaf of abelian groups at the empty open is a subsingleton.
example : Subsingleton (S.obj.obj (op (⊥ : Opens X))) := by
  sorry

-- Which pieces exist?
#check @Presieve.IsSheafFor
#check @CategoryTheory.forget
#check @AddCommGrpCat.adj
#check @Adjunction.whiskerRight
#check @Adjunction.whiskerLeft
#check @CategoryTheory.yonedaEquiv
#check @CategoryTheory.Sheaf.cond
#check @CategoryTheory.Presieve.IsSheafFor
#check @CategoryTheory.isSheaf_iff_isSheaf_forall
#check @CategoryTheory.Presieve.isSheaf_iff_forall

end Probe