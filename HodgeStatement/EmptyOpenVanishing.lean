/-
Copyright (c) 2026 Soodok. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Soodok
-/
import HodgeStatement.EmptyComplement

/-!
# The empty-open restriction is zero: gap three, closed

`EmptyComplement` reduced `empty_complement_restriction_is_zero` to the canonical form
`restriction_from_empty_is_zero_obligation`: for every variety `X` and degree `k`, the restriction
map `bettiQRestrict X ⊥ k` out of the empty open is zero.  It recorded, correctly, that the reason
the map should vanish is *not* that the free sheaf on the empty open has no generators -- it has
one, living at `⊥` itself -- but that a sheaf's section set over the empty open is trivial.

This module turns that reason into a proof, and hence discharges the obligation.

## The argument

1. **The empty sieve covers the empty open vacuously.**  `Opens.grothendieckTopology X` is defined
   so that a sieve `S` covers `U` when every point of `U` lies in some member of `S`.  For
   `U = ⊥` there are no points, so *every* sieve covers `⊥`, the empty one included
   (`bot_sieve_mem`).

2. **A sheaf of abelian groups has a subsingleton section set at `⊥`.**  Apply the sheaf condition
   to the empty sieve: a family of elements for the empty presieve is vacuous, hence compatible, and
   any two putative amalgamations are equal (`subsingleton_sections_bot`).

3. **`Hom(freeZ X ⊥, S)` is a subsingleton.**  Two adjunctions in a row: sheafification
   (`presheafToSheaf ⊣ sheafToPresheaf`) and, whiskered along `yoneda.obj ⊥`, the free-forget
   adjunction `AddCommGrpCat.free ⊣ forget`.  Chaining them with the Yoneda lemma identifies
   `freeZ X ⊥ ⟶ S` with `(S.obj ⋙ forget).obj (op ⊥)`, which step 2 makes trivial
   (`subsingleton_hom_freeZ_bot`).

4. **`freeZ X ⊥` is a zero object.**  Take `S := freeZ X ⊥` in step 3: the identity is equal to the
   zero morphism, which is exactly `IsZero.iff_id_eq_zero` (`freeZ_bot_isZero`).

5. **Therefore the restriction is zero.**  `HypercohomologyOn X ⊥ K k` is a hom-space out of the
   zero object `ℤ_⊥[0]`, hence a subsingleton (`subsingleton_hypercohomologyOn_bot`), so every
   `ℚ`-linear map into it is zero (`bettiQRestrict_bot_eq_zero`).

Nothing here is a `sorry`, an axiom, or an assumption: step 4 in particular is the statement that
was previously listed as an open obligation, now proved.
-/

namespace HodgeStatement

open CategoryTheory TopologicalSpace CategoryTheory.Limits Opposite
open scoped Topology HodgeStatement

/-! ### 1. The empty sieve covers the empty open -/

/-- Every sieve, including the empty one, covers `⊥ : Opens X` -- vacuously, because `⊥` has no
points.  This is the topological fact the whole module rests on. -/
theorem bot_sieve_mem {X : TopCat.{0}} (S : Sieve (⊥ : Opens X)) :
    S ∈ Opens.grothendieckTopology X (⊥ : Opens X) := by
  rw [Opens.mem_grothendieckTopology]
  intro x hx
  exact absurd hx (by simp)

/-! ### 2. Sheaves have subsingleton sections at the empty open -/

/-- The section set of a sheaf of abelian groups over the empty open is a subsingleton.  The proof
is the sheaf condition applied to the empty sieve: the family of elements is vacuous, so compatible,
and its amalgamation is unique. -/
theorem subsingleton_sections_bot {X : TopCat.{0}} (S : AbSheaf X) :
    Subsingleton ((S.obj ⋙ forget AddCommGrpCat).obj (op (⊥ : Opens X))) := by
  let P : (Opens X)ᵒᵖ ⥤ Type := S.obj ⋙ forget AddCommGrpCat
  have hsheafP : Presheaf.IsSheaf (Opens.grothendieckTopology X) P :=
    Presheaf.isSheaf_comp_of_isSheaf _ _ _ S.property
  have hsheafT : Presieve.IsSheaf (Opens.grothendieckTopology X) P :=
    (isSheaf_iff_isSheaf_of_type (J := Opens.grothendieckTopology X) P).1 hsheafP
  have hfor : Presieve.IsSheafFor P ((⊥ : Sieve (⊥ : Opens X)) : Presieve (⊥ : Opens X)) :=
    hsheafT (⊥ : Sieve (⊥ : Opens X)) (bot_sieve_mem (X := X) _)
  obtain ⟨t, _, ht⟩ := hfor (fun _ _ hf => hf.elim) (by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ _
    exact h₁.elim)
  refine ⟨fun a b => ?_⟩
  exact (ht a fun _ _ hf => hf.elim).trans (ht b fun _ _ hf => hf.elim).symm

/-! ### 3. `Hom(ℤ_⊥, S)` is trivial -/

/-- Adjoint-transport of `freeZ X ⊥ ⟶ S` into the section set of `S` at `⊥`: sheafification, then
the whiskered free-forget adjunction.  Written as its own equivalence so that step 4 can use it at
`S := freeZ X ⊥`. -/
noncomputable def hom_freeZ_bot_equiv {X : TopCat.{0}} (S : AbSheaf X) :
    (freeZ X (⊥ : Opens X) ⟶ S) ≃
      (yoneda.obj (⊥ : Opens X) ⟶ S.obj ⋙ forget AddCommGrpCat) := by
  refine (sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat).homEquiv _ _ |>.trans ?_
  exact (AddCommGrpCat.adj.whiskerRight ((Opens X)ᵒᵖ)).homEquiv (yoneda.obj (⊥ : Opens X)) S.obj

/-- Natural transformations out of the representable at `⊥` into the underlying type-presheaf of
`S` are unique, by Yoneda plus step 2. -/
theorem subsingleton_yoneda_bot {X : TopCat.{0}} (S : AbSheaf X) :
    Subsingleton (yoneda.obj (⊥ : Opens X) ⟶ S.obj ⋙ forget AddCommGrpCat) := by
  haveI := subsingleton_sections_bot S
  exact ⟨fun a b => yonedaEquiv.injective (Subsingleton.elim _ _)⟩

/-- **The free sheaf on the empty open is initial in a strong sense**: every morphism into any sheaf
is unique. -/
theorem subsingleton_hom_freeZ_bot {X : TopCat.{0}} (S : AbSheaf X) :
    Subsingleton (freeZ X (⊥ : Opens X) ⟶ S) := by
  haveI := subsingleton_yoneda_bot S
  exact ⟨fun a b => (hom_freeZ_bot_equiv S).injective (Subsingleton.elim _ _)⟩

/-! ### 4. `ℤ_⊥` is a zero object -/

/-- **The obligation of `EmptyComplement`, proved.**  The free abelian sheaf on the empty open is a
zero object: apply `subsingleton_hom_freeZ_bot` at `S := freeZ X ⊥` to learn `𝟙 = 0`. -/
theorem freeZ_bot_isZero {X : TopCat.{0}} :
    IsZero (freeZ X (⊥ : Opens X)) := by
  haveI := abelianAbSheaf X
  haveI := subsingleton_hom_freeZ_bot (X := X) (S := freeZ X (⊥ : Opens X))
  exact (IsZero.iff_id_eq_zero _).2 (Subsingleton.elim _ _)

/-! ### 5. The restriction map out of the empty open vanishes -/

/-- Hypercohomology over the empty open is a subsingleton in every degree: it is a hom-space *out of*
the zero object `ℤ_⊥[0]`. -/
theorem subsingleton_hypercohomologyOn_bot {X : TopCat.{0}}
    (K : CochainComplex (AbSheaf X) ℤ) (k : ℤ) :
    Subsingleton (HypercohomologyOn X (⊥ : Opens X) K k) := by
  have hz : IsZero ((DerivedCategory.singleFunctor (AbSheaf X) 0).obj (freeZ X (⊥ : Opens X))) :=
    Functor.map_isZero (DerivedCategory.singleFunctor (AbSheaf X) 0) (freeZ_bot_isZero (X := X))
  obtain ⟨u⟩ := hz.unique_to ((DerivedCategory.Q.obj K)⟦k⟧)
  exact ⟨fun a b => (u.uniq a).trans (u.uniq b).symm⟩

/-- The original obligation holds: the `ℚ`-linear restriction out of the empty open is the zero map.
Proved, not assumed. -/
theorem bettiQRestrict_bot_eq_zero {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℤ) :
    bettiQRestrict X.topCat (⊥ : Opens X.topCat) k = 0 := by
  haveI : Subsingleton (BettiQOn X.topCat (⊥ : Opens X.topCat) k) :=
    subsingleton_hypercohomologyOn_bot (X := X.topCat)
      ((CochainComplex.singleFunctor (AbSheaf X.topCat) 0).obj
        (constSheaf X.topCat (AddCommGrpCat.of ℚ))) k
  exact LinearMap.ext fun _ => Subsingleton.elim _ _

/-- **`EmptyComplement`'s open obligation, now a theorem.** -/
theorem restriction_from_empty_is_zero_obligation_holds :
    restriction_from_empty_is_zero_obligation := by
  intro N d X k
  exact bettiQRestrict_bot_eq_zero X k

/-- Consequently the original, non-canonical form of the obligation also holds, and coniveau zero
becomes available with purity alone. -/
theorem empty_complement_restriction_is_zero_holds :
    empty_complement_restriction_is_zero :=
  empty_complement_restriction_of_empty_restriction
    restriction_from_empty_is_zero_obligation_holds


/-! ### 6. The contrast that makes step 1 non-vacuous -/

/-- **The sharp companion to `bot_sieve_mem`.**  On a nonempty space the empty sieve does *not*
cover `⊤`.  So step 1 is a statement about emptiness, not a statement about everything: the
coverage of `⊥` comes from there being no points to witness, and the moment there is a point the
same sieve stops covering.  Recorded as a theorem so that the argument cannot be read as "the
empty sieve covers anything". -/
theorem empty_sieve_not_cover_top_of_nonempty {X : TopCat.{0}} [Nonempty X] :
    (⊥ : Sieve (⊤ : Opens X)) ∉ Opens.grothendieckTopology X (⊤ : Opens X) := by
  rw [Opens.mem_grothendieckTopology]
  intro h
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨V, f, hf, hx⟩ := h x (show x ∈ (⊤ : Opens X) from trivial)
  exact hf

end HodgeStatement
