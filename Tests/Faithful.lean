import HodgeStatement.Faithful

/-!
# Identity and non-vacuity at the entry point

A build proves each declaration elaborates. It does not prove that the declaration at the entry
point is the *same* proposition upstream defines, nor that the non-vacuity witnesses exported are
the ones intended. Both are checked here.

The first two examples are `rfl`: any edit that restates the proposition at the entry point instead
of re-exporting it stops compiling.
-/

namespace Tests.Faithful

open HodgeStatement HodgeStatement.Faithful

open scoped Topology

/-- `clayHodgeFaithful` is `OrdinaryHodgeConjecture`, definitionally. -/
example : clayHodgeFaithful = OrdinaryHodgeConjecture := rfl

/-- `grothendieckHodgeFaithful` is `GeneralizedHodgeConjecture`, definitionally. -/
example : grothendieckHodgeFaithful = GeneralizedHodgeConjecture := rfl

/-- The classical statement is derived from the generalized one inside Lean. -/
example : grothendieckHodgeFaithful → clayHodgeFaithful :=
  clayHodgeFaithful_of_grothendieck

/-- Non-vacuity: the filtration is decreasing. -/
example {N d : ℕ} (X : SmoothProjectiveVariety N d) (k p q : ℕ) (hpq : p ≤ q) :
    hodgeFiltration X k q ≤ hodgeFiltration X k p :=
  clayHodgeFaithful_filtration_antitone X k p q hpq

/-- Non-vacuity: the filtration starts at the whole group. -/
example {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ) :
    hodgeFiltration X k 0 = ⊤ :=
  clayHodgeFaithful_filtration_zero X k

/-- The domain is inhabited: `ℂℙ^0` has Zariski dimension zero. -/
example : zariskiDim (Set.univ : Set (CP 0)) = 0 :=
  clayHodgeFaithful_cp0_dim

/-- The hypothesis at `(2p,p)` is the textbook condition, both directions. -/
example {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat ((2 * p : ℕ) : ℤ))) :
    HasHodgeConiveau X (2 * p) p H ↔ complexify H ≤ hodgeComponent X (2 * p) p p :=
  clayHodgeFaithful_component_iff X p H

/-- The two descriptions of a Hodge class give the same conjecture. -/
example : clayHodgeFaithful ↔ clayHodgeFaithful_coniveauForm :=
  clayHodgeFaithful_forms_agree

/-- The easy direction of the Hodge conjecture, for every cycle class, with no conjecture used. -/
example {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ)
    (D : CycleClassDatum X) (Z : D.Cycle p) :
    HasHodgeConiveau X (2 * p) p (Submodule.span ℚ {D.cl p Z}) ∧
      HasGeometricConiveau X (2 * p) p (Submodule.span ℚ {D.cl p Z}) :=
  clayHodgeFaithful_easyDirection X p D Z

/-- The zero class is admissible -- the negative result behind "the two properties do not pin the
map". -/
example {N d : ℕ} (X : SmoothProjectiveVariety N d) (Cycle : ℕ → Type)
    (support : ∀ p : ℕ, Cycle p → Set (CP N))
    (hclosed : ∀ p (Z : Cycle p), IsClosed[zariskiTopology N] (support p Z)) :
    IsAdmissibleCycleClassMap (X := X) Cycle support hclosed (fun _ _ => 0) :=
  clayHodgeFaithful_admissible_zero X Cycle support hclosed

/-- Beyond the cohomological degree the conjecture's implication holds with no remaining
hypothesis beyond the coniveau one. -/
example {N d : ℕ} (X : SmoothProjectiveVariety N d) {k c : ℕ} (hc : k < c)
    (H : Submodule ℚ (BettiQ X.topCat k)) (h : HasHodgeConiveau X k c H) :
    HasGeometricConiveau X k c H :=
  clayHodgeFaithful_out_of_degree X hc H h


 /-- The widened range: `k < 2c`, not `k < c`, with no hypotheses. -/
 example {N d : ℕ} (X : SmoothProjectiveVariety N d) {k c : ℕ} (hc : k < 2 * c)
     (H : Submodule ℚ (BettiQ X.topCat k)) (h : HasHodgeConiveau X k c H) :
     HasGeometricConiveau X k c H :=
   clayHodgeFaithful_out_of_range X hc H h

 /-- The old `k < c` statement is an instance of the widened one. -/
 example {N d : ℕ} (X : SmoothProjectiveVariety N d) {k c : ℕ} (hc : k < c)
     (H : Submodule ℚ (BettiQ X.topCat k)) (h : HasHodgeConiveau X k c H) :
     HasGeometricConiveau X k c H :=
   clayHodgeFaithful_out_of_range X (by omega) H h

 /-- The bound is attained: at `k = 2c` an admissible index exists, so the collapse to
 `complexify H = ⊥` fails and the argument cannot be pushed further. -/
 example {k c : ℕ} (hc : 2 * c ≤ k) : ∃ p : Fin (k + 1), c ≤ p.1 ∧ c ≤ k - p.1 :=
   exists_index_of_two_mul_le hc

 /-- The Hodge components come in conjugate pairs: `H^{p,q} = conjSubmodule H^{q,p}`. -/
 example {N d : ℕ} (X : SmoothProjectiveVariety N d) (k p q : ℕ) :
     hodgeComponent X k p q = conjSubmodule (hodgeComponent X k q p) :=
   clayHodgeFaithful_component_swap X k p q

 /-- Membership form of the swap. -/
 example {N d : ℕ} (X : SmoothProjectiveVariety N d) (k p q : ℕ)
     (x : BettiC X.topCat (k : ℤ)) :
     x ∈ hodgeComponent X k p q ↔ bettiConj X.topCat (k : ℤ) x ∈ hodgeComponent X k q p :=
   clayHodgeFaithful_mem_component_swap X k p q x

  /-- The degree bound: a nonzero Hodge-coniveau-`c` class cannot occur below degree `2c`. -/
 example {N d : ℕ} (X : SmoothProjectiveVariety N d) {k c : ℕ}
     {H : Submodule ℚ (BettiQ X.topCat k)} (hH : H ≠ ⊥)
     (h : HasHodgeConiveau X k c H) : 2 * c ≤ k :=
   clayHodgeFaithful_degree_bound X hH h

 /-- Disjunctive form, covering the vanishing case. -/
 example {N d : ℕ} (X : SmoothProjectiveVariety N d) {k c : ℕ}
     {H : Submodule ℚ (BettiQ X.topCat k)} (h : HasHodgeConiveau X k c H) :
     H = ⊥ ∨ 2 * c ≤ k :=
   clayHodgeFaithful_degree_bound_or_bot X h

  /-- The whole Hodge decomposition family is invariant under conjugation. -/
 example {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
     (H : Submodule ℚ (BettiQ X.topCat k)) :
     conjSubmodule (hodgePart X k H) = hodgePart X k H :=
   clayHodgeFaithful_decomposition_conj X k H

 /-- Every sub-Hodge structure has conjugation-invariant complexification. -/
 example {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
     {H : Submodule ℚ (BettiQ X.topCat k)} (h : IsHodgeSubstructure X k H) :
     conjSubmodule (complexify H) = complexify H :=
   clayHodgeFaithful_substructure_conj X k h

 /-- The summands are NOT individually fixed -- they are permuted by `p ↦ k - p`. -/
 example {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
     (H : Submodule ℚ (BettiQ X.topCat k)) (p : Fin (k + 1)) :
     conjSubmodule (hodgeSummand X k H p) = hodgeSummand X k H (Fin.rev p) :=
   conjSubmodule_hodgeSummand X k H p

  /-- The ordinary conjecture sits exactly at `2c = k`, i.e. on the boundary where the degree
 bound stops biting. This is why it is not vacuous. -/
 example (p : ℕ) : ¬ (2 * p < 2 * p) := (ordinary_index_is_at_the_bound p).2

 /-- And the admissible index survives at the ordinary conjecture's own numbers. -/
 example (p : ℕ) : ∃ q : Fin (2 * p + 1), p ≤ q.1 ∧ p ≤ 2 * p - q.1 :=
   ordinary_coniveau_index_admissible p

  /-- Inside a sub-Hodge structure, the (p,q) and (q,p) pieces are conjugate. -/
 example {N d : ℕ} (X : SmoothProjectiveVariety N d) (k p q : ℕ)
     {H : Submodule ℚ (BettiQ X.topCat k)} (hH : IsHodgeSubstructure X k H) :
     conjSubmodule (complexify H ⊓ hodgeComponent X k p q)
       = complexify H ⊓ hodgeComponent X k q p :=
   conjSubmodule_complexify_inf_hodgeComponent X k hH p q

 /-- Gap three is closed: the empty-open restriction vanishes unconditionally. -/
 example : clayHodgeFaithful_emptyRestriction_obligation :=
   clayHodgeFaithful_emptyRestriction_holds

 /-- And coniveau zero now needs purity alone. -/
 example {N d : ℕ} (X : SmoothProjectiveVariety N d)
     (hX : zariskiDim X.carrier ≤ (d : WithBot ℕ∞)) (k : ℕ)
     (H : Submodule ℚ (BettiQ X.topCat k)) (h : HasHodgeConiveau X k 0 H) :
     HasGeometricConiveau X k 0 H :=
   clayHodgeFaithful_zero_of_pure X hX k H h


 /-- The contrast: on a nonempty space the empty sieve does not cover `top`, so the vanishing
 theorem above is about emptiness and not about everything. -/
 example {X : TopCat.{0}} [Nonempty X] :
     (⊥ : CategoryTheory.Sieve (⊤ : TopologicalSpace.Opens X)) ∉
       _root_.Opens.grothendieckTopology X (⊤ : TopologicalSpace.Opens X) :=
   clayHodgeFaithful_emptyCoverContrast


 /-- `H_ℂ` is conjugation-invariant for EVERY rational subspace, with no substructure hypothesis. -/
 example {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
     (H : Submodule ℚ (BettiQ X.topCat k)) :
     conjSubmodule (complexify H) = complexify H :=
   clayHodgeFaithful_complexify_conj X k H

 /-- And the `(p,q)` piece inside `H_ℂ` swaps to `(q,p)` with no hypothesis at all. -/
 example {N d : ℕ} (X : SmoothProjectiveVariety N d) (k p q : ℕ)
     (H : Submodule ℚ (BettiQ X.topCat k)) :
     conjSubmodule (complexify H ⊓ hodgeComponent X k p q)
       = complexify H ⊓ hodgeComponent X k q p :=
   clayHodgeFaithful_component_conj_inf X k H p q

 /-- Complexification commutes with suprema of any size, not only binary joins. -/
 example {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ) {ι : Type*}
     (H : ι → Submodule ℚ (BettiQ X.topCat k)) :
     complexify (⨆ i, H i) = ⨆ i, complexify (H i) :=
   clayHodgeFaithful_complexify_iSup X k H

 /-- And with a set-indexed supremum, i.e. over all admissible subspaces at once. -/
 example {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
     (S : Set (Submodule ℚ (BettiQ X.topCat k))) :
     complexify (sSup S) = ⨆ (P : S), complexify (P : Submodule ℚ (BettiQ X.topCat k)) :=
   clayHodgeFaithful_complexify_sSup X k S

 /-- Every coniveau level exists: a greatest subspace of Hodge coniveau ≥ c. -/
 example {N d : ℕ} (X : SmoothProjectiveVariety N d) (k c : ℕ) :
     ∃ Hmax : Submodule ℚ (BettiQ X.topCat k),
       HasHodgeConiveau X k c Hmax ∧
         ∀ H : Submodule ℚ (BettiQ X.topCat k), HasHodgeConiveau X k c H → H ≤ Hmax :=
   clayHodgeFaithful_coniveau_level_exists X k c

 /-- And the condition is closed under suprema of any size. -/
 example {N d : ℕ} (X : SmoothProjectiveVariety N d) {k c : ℕ} {ι : Type*}
     {H : ι → Submodule ℚ (BettiQ X.topCat k)}
     (hH : ∀ i, HasHodgeConiveau X k c (H i)) :
     HasHodgeConiveau X k c (⨆ i, H i) :=
   clayHodgeFaithful_coniveau_iSup X hH

 /-- The coniveau filtration: levels decrease as the codimension requirement grows. -/
 example {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ) {c c' : ℕ} (hcc : c ≤ c') :
     coniveauLevel X k c' ≤ coniveauLevel X k c :=
   clayHodgeFaithful_coniveauLevel_antitone X k hcc

 /-- And it terminates: above k / 2 the level is zero. -/
 example {N d : ℕ} (X : SmoothProjectiveVariety N d) {k c : ℕ} (hc : k < 2 * c) :
     coniveauLevel X k c = ⊥ :=
   clayHodgeFaithful_coniveauLevel_terminates X hc

 /-- Maximality: every admissible H lies inside the level. -/
 example {N d : ℕ} (X : SmoothProjectiveVariety N d) (k c : ℕ)
     {H : Submodule ℚ (BettiQ X.topCat k)} (hH : HasHodgeConiveau X k c H) :
     H ≤ coniveauLevel X k c :=
   clayHodgeFaithful_le_coniveauLevel X k c hH

 /-- The conjecture can be stated with one canonical object per (k, c) instead of quantifying
     over every admissible subspace. -/
 example : grothendieckHodgeFaithful ↔ clayHodgeFaithful_levelForm :=
   clayHodgeFaithful_levelForm_iff

 /-- And the equivalence is the one proved in LevelForm, not a re-statement. -/
 example : GeneralizedHodgeConjecture ↔ generalizedHodgeConjectureLevelForm :=
   generalizedHodgeConjecture_iff_levelForm

 /-- The single-witness form of the ordinary conjecture implies it as stated. -/
 example (h : clayHodgeFaithful_ordinaryLevelForm) : clayHodgeFaithful :=
   clayHodgeFaithful_ordinary_of_levelForm h

 /-- Every Hodge class at the ordinary index lies in its coniveau level. -/
 example {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ)
     (α : BettiQ X.topCat (2 * p : ℕ))
     (hα : bettiToComplex X.topCat (2 * p : ℕ) α ∈ hodgeComponent X (2 * p) p p) :
     α ∈ coniveauLevel X (2 * p) p :=
   clayHodgeFaithful_mem_level_of_hodgeClass X p α hα

 /-- There is a greatest rational sub-Hodge structure of H^k (the c = 0 level). -/
 example {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ) :
     ∃ Hmax : Submodule ℚ (BettiQ X.topCat k),
       IsHodgeSubstructure X k Hmax ∧
         ∀ H : Submodule ℚ (BettiQ X.topCat k), IsHodgeSubstructure X k H → H ≤ Hmax :=
   clayHodgeFaithful_greatest_subHodge X k
 end Tests.Faithful