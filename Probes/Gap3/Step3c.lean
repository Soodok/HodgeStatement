import HodgeStatement.BettiCohomology

open CategoryTheory TopologicalSpace CategoryTheory.Limits Opposite
open scoped HodgeStatement

namespace Probe

variable {X : TopCat.{0}}

theorem bot_sieve_mem : (⊥ : Sieve (⊥ : Opens X)) ∈ Opens.grothendieckTopology X (⊥ : Opens X) := by
  rw [Opens.mem_grothendieckTopology]
  intro x hx
  exact absurd hx (by simp)

theorem subsingleton_sections_bot (S : HodgeStatement.AbSheaf X) :
    Subsingleton ((S.obj ⋙ forget AddCommGrpCat).obj (op (⊥ : Opens X))) := by
  let P : (Opens X)ᵒᵖ ⥤ Type := S.obj ⋙ forget AddCommGrpCat
  have hsheafP : Presheaf.IsSheaf (Opens.grothendieckTopology X) P :=
    Presheaf.isSheaf_comp_of_isSheaf _ _ _ S.property
  have hsheafT : Presieve.IsSheaf (Opens.grothendieckTopology X) P :=
    (isSheaf_iff_isSheaf_of_type (J := Opens.grothendieckTopology X) P).1 hsheafP
  have hfor : Presieve.IsSheafFor P ((⊥ : Sieve (⊥ : Opens X)) : Presieve (⊥ : Opens X)) :=
    hsheafT (⊥ : Sieve (⊥ : Opens X)) bot_sieve_mem
  obtain ⟨t, _, ht⟩ := hfor (fun _ _ hf => hf.elim) (by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ _
    exact h₁.elim)
  refine ⟨fun a b => ?_⟩
  exact (ht a fun _ _ hf => hf.elim).trans (ht b fun _ _ hf => hf.elim).symm

noncomputable def hom_freeZ_bot_equiv (S : HodgeStatement.AbSheaf X) :
    (HodgeStatement.freeZ X (⊥ : Opens X) ⟶ S) ≃
      (yoneda.obj (⊥ : Opens X) ⟶ S.obj ⋙ forget AddCommGrpCat) := by
  refine (sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat).homEquiv _ _ |>.trans ?_
  exact (AddCommGrpCat.adj.whiskerRight ((Opens X)ᵒᵖ)).homEquiv (yoneda.obj (⊥ : Opens X)) S.obj

theorem subsingleton_yoneda_bot (S : HodgeStatement.AbSheaf X) :
    Subsingleton (yoneda.obj (⊥ : Opens X) ⟶ S.obj ⋙ forget AddCommGrpCat) := by
  haveI := subsingleton_sections_bot S
  exact ⟨fun a b => yonedaEquiv.injective (Subsingleton.elim _ _)⟩

theorem subsingleton_hom_freeZ_bot (S : HodgeStatement.AbSheaf X) :
    Subsingleton (HodgeStatement.freeZ X (⊥ : Opens X) ⟶ S) := by
  haveI := subsingleton_yoneda_bot S
  exact ⟨fun a b => (hom_freeZ_bot_equiv S).injective (Subsingleton.elim _ _)⟩

theorem freeZ_bot_isZero : Limits.IsZero (HodgeStatement.freeZ X (⊥ : Opens X)) := by
  haveI := HodgeStatement.abelianAbSheaf X
  haveI := subsingleton_hom_freeZ_bot (X := X) (S := HodgeStatement.freeZ X (⊥ : Opens X))
  exact (IsZero.iff_id_eq_zero _).2 (Subsingleton.elim _ _)

end Probe