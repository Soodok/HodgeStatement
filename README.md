# HodgeStatement

A self-contained, zero-`sorry`, standard-axioms-only Lean 4 formalization of **Grothendieck's
amended Generalized Hodge Conjecture** and **the classical Hodge Conjecture**, built on Mathlib
`v4.36.0` with no schemes, no manifold atlases, no Kähler metrics, no harmonic analysis, no Stokes
integration, and no cycle-class map.

This repository is a **superset** of [`hodge-computer/statement`](https://github.com/hodge-computer/statement)
(commit `f65f5af`, Apache-2.0), whose five statement modules are vendored here verbatim. Every
addition is listed in [`ADDITIONS.md`](ADDITIONS.md).

## What is here

| Module | Content |
|---|---|
| `HodgeStatement.ProjectiveVariety` | smooth projective varieties `X ⊆ ℂℙ^N`, Zariski Krull dimension |
| `HodgeStatement.HolomorphicDeRham` | `Ω^{•,hol}_{X^an}`, basic locally-holomorphic forms on the affine cone |
| `HodgeStatement.BettiCohomology` | derived sheaf cohomology, hypercohomology, excision/restriction, conjugation, Hodge filtration |
| `HodgeStatement.Statement` | `GeneralizedHodgeConjecture`, `OrdinaryHodgeConjecture` |
| `HodgeStatement.SanityChecks` | non-vacuity: filtration decreasing and starting at `⊤`, `ℂℙ^0` has dimension 0 |
| `HodgeStatement.` *(28 more)* | the structure theorems below |
| `HodgeStatement.Faithful` | the production entry point |

The first five are upstream. The rest are ours.

## What the additions establish

The upstream statement is faithful but says nothing about the **structure** of the objects in it.
The 29 extra modules prove that the definitions behave as the textbook says they should — which is
what makes the statement checkable by a reader rather than merely well-typed:

**The Hodge side meets the textbook condition.**
`hasHodgeConiveau_two_mul_iff`: `HasHodgeConiveau X (2p) p H ⟺ complexify H ≤ H^{p,p}`.
The ported generalized statement's hypothesis, read at degree `2p` and coniveau `p`, is exactly
the textbook condition on a rational Hodge class. Both directions are proved.

**The two wordings of the Clay statement agree.**
`ordinaryHodgeConjecture_iff_coniveauForm`: describing a Hodge class as "its line has coniveau
`≥ p`" or as "its complexification lies in `H^{p,p}`" gives the same conjecture. Proved both
ways — so the formalization's meaning does not depend on which description is chosen.

**Coefficient extension is injective.**
`bettiToComplex_injective`, `complexify_eq_bot_iff`. A rational subspace vanishes **iff** its
complexification does. Non-trivial: it needs a `ℚ`-linear left inverse of `ℚ → ℂ`, which exists
because `ℚ` is a division ring — a ring homomorphism `ℂ → ℚ` does **not** exist and is not what
is needed. (Credit: `hodge-computer/statement` PR #1.)

**The coniveau predicates are monotone, and the unconditional range is wider than it looked.**
`hasHodgeConiveau_antitone`, `hasGeometricConiveau_antitone`, and
`generalizedHodgeConjecture_of_lt_two_mul_unconditional`: for `k < 2c` the generalized conjecture
holds with **no hypotheses at all**.

Why `2c` and not `c`: `HasHodgeConiveau` asks for an index `p` with `c ≤ p` **and** `c ≤ k - p`.
Both together force `2c ≤ k` (`two_mul_le_of_both`), so the defining family is already empty
below `2c`. And the bound is attained — at `k = 2c` the index `p = c` works
(`exists_index_of_two_mul_le`) — so it cannot be pushed further. This strictly widens the earlier
`k < c` result, which remains as `generalizedHodgeConjecture_of_lt_two_mul_subsumes`.

**The easy direction of the Hodge conjecture, for every cycle class.**
`hodgeConjecture_holds_for_cycleClasses`: a class coming from a codimension-`p` algebraic cycle
satisfies both the hypothesis and the conclusion. This needs no conjecture.

**…but the cycle-class map is not pinned by its advertised properties.**
`zero_satisfies_class_properties` and `isAdmissible_zero/add/smul`: the zero class also satisfies
both properties, and the admissible set is closed under addition and rational scaling — so it is
either `{0}` or the entire line, and **no argument of this shape can single out the geometric
class**. This is a proved **negative** result, recorded so that no claim of "pinned cycle class" can
be made on the strength of those two properties.

**The domain is inhabited.** `smoothProjectiveVariety_zero_zero_inhabited`, `generalizedHodgeConjecture_domain_inhabited`.
A statement quantified over an empty domain is true for free; this rules that out for `ℂℙ^0`.

**The Hodge components come in conjugate pairs.** `hodgeComponent_swap`: `H^{p,q} = \overline{H^{q,p}}`,
and `mem_hodgeComponent_swap_iff` in membership form. The definitions were in the upstream port;
their symmetry was not, and it is what makes the two index orderings of one Hodge piece the same
object rather than a convention. The proof consumes injectivity of conjugation through
`conjSubmodule_map_inf`, where `Submodule.map_inf` applies only because `bettiConj` is an equiv.

**The filtration actually terminates.** `hodgeComponent_eq_bot_of_gt` and friends: `H^{p,q} = ⊥`
for `p > d`.

**The whole decomposition family is conjugation-invariant.** `conjSubmodule_hodgePart`: the sum
`⨆ p, H_ℂ ⊓ H^{p,k-p}` that `IsHodgeSubstructure` equates with `complexify H` is fixed by
conjugation. This is *not* pointwise: `conjSubmodule_hodgeSummand` shows the `p`-th summand goes to
the `(k-p)`-th one. So the invariance is a reindexing by `Fin.rev`, proved by `le_antisymm` with
`iSup_le` on both sides rather than by a single reindex identity — the two failures that route
cost are recorded in the module docstring. Consequence: every rational sub-Hodge structure has
conjugation-invariant complexification (`conjSubmodule_complexify_of_isHodgeSubstructure`).


**And the invariance is unconditional — the substructure hypothesis was never needed.**
`conjSubmodule_complexify` (in `BettiCohomology`, next to `conjSubmodule`) proves
`conjSubmodule (complexify H) = complexify H` for *every* rational `H`, because each generator
`bettiToComplex x` with `x` rational is fixed by conjugation. The earlier
`conjSubmodule_complexify_of_isHodgeSubstructure` derived the same equation from
`IsHodgeSubstructure`; that route proves a weaker statement than what holds and made the hypothesis
look load-bearing. Consequence worth stating plainly: a docstring in this repository used to claim
that without the substructure hypothesis the conjugated intersection would be `H_ℂ^c ⊓ H^{q,p}`
rather than `H_ℂ ⊓ H^{q,p}`. It is not — `H_ℂ^c = H_ℂ` always — and
`conjSubmodule_complexify_inf_hodgeComponent'` now proves the intersection swaps with no
hypothesis. The false claim is recorded in the docstring rather than deleted.
**The ordinary conjecture has a single-witness strengthening, and it is one-directional.** As stated,
each Hodge class `α ∈ H^{2p}(X, ℚ)` gets its own closed `Z_α`; the level form asks for one `Z` serving
every class at that index, i.e. `HasGeometricConiveau X (2p) p (coniveauLevel X (2p) p)`.
`ordinaryHodgeConjecture_of_levelForm` proves the strengthening implies the original: every Hodge
class lies in the level (`hasHodgeConiveau_span_singleton_iff_component` gives the line's coniveau, and
`le_coniveauLevel` puts it inside), so the level's witness serves all of them.

**The converse is not derivable here, and that is the point of recording it.** It would need geometric
coniveau closed under suprema over subspaces with *different* witness sets; `ConiveauAsymmetry` proves
that only for a COMMON witness and says why: two kernels with different `Z` may meet in something too
small. So unlike the generalized conjecture — where the level form IS equivalent, because down-closure
suffices — the ordinary level form is a genuine strengthening. Not proved: that it is *strictly*
stronger, which would need a variety with two distinct Hodge summands.

**The conjecture has a level form, and it is equivalent.** `generalizedHodgeConjecture_iff_levelForm`:
the statement `∀ H admissible, conclusion H` over an unidentified set of subspaces is equivalent to
`∀ k c, conclusion (coniveauLevel X k c)`, i.e. to checking one canonical object per `(k, c)`. The
`→` direction is trivial (the level is admissible); the `←` direction is where the content is and it
rests on geometric coniveau being **downward closed** (`hasGeometricConiveau_of_le`) — without that
the two forms would not be equivalent. This is the asymmetry `ConiveauAsymmetry` records: geometric
coniveau is down-closed, Hodge coniveau is up-closed. What the reformulation buys: the quantifier
over all admissible subspaces disappears, leaving a finite list of objects `(X, k, c)`. What it does
not buy: no new evidence for the conjecture itself, and `coniveauLevel` is not computed for any
variety.

**There is a greatest rational sub-Hodge structure of `H^k`.** `exists_greatest_subHodgeStructure`:
the `c = 0` level, spelled out as the canonical object readers of the theory already care about,
rather than only as an instance of the level-existence theorem. Note what it does not say: it does
**not** say that greatest structure is `⊤`. Being the greatest sub-Hodge structure is compatible with
ambient cohomology having pieces outside every sub-Hodge structure — that would contradict the full
Hodge decomposition. The distinction is exactly the open quasi-isomorphism gap, and the module says so
at the point where a reader might otherwise assume `F^0 = ⊤`.

**The coniveau filtration exists as a function.** `coniveauLevel X k c` is the greatest subspace of
Hodge coniveau `≥ c`, and it is proved admissible (`coniveauLevel_isAdmissible`), maximal
(`le_coniveauLevel`), decreasing (`coniveauLevel_antitone`), and terminating: zero for `k < 2c`
(`coniveauLevel_eq_bot_of_lt_two_mul`). Before this file the repository had an existence statement
per level and no function; a filtration is a function.

One property the reader of a Hodge filtration will expect is **not** proved and is **not derivable**
from these hypotheses: `coniveauLevel X k 0 = ⊤`. At `c = 0` admissibility reads
`H_ℂ = ⨆ p, H_ℂ ⊓ H^{p,k-p}`, which for `H = ⊤` is the full Hodge decomposition — precisely what the
open quasi-isomorphism obligation would supply. An earlier draft of the module tried to prove it;
the failure was not technical, it was an attempt to obtain the missing theorem by accident. That is
written into the module docstring so the expectation is corrected at the point where it arises.

**Every coniveau level exists.** `exists_maximal_hasHodgeConiveau`: for each `(k, c)` there is a
greatest subspace of Hodge coniveau `≥ c`, i.e. one admissible `Hmax` containing every admissible
`H`. Grothendieck's coniveau filtration is built from these levels; a repository that can only say
"`H` has coniveau `≥ c`" without exhibiting the greatest such `H` has no filtration to speak of,
only a predicate. The proof is `hasHodgeConiveau_iSup` (the family form of `hasHodgeConiveau_sup`:
the condition is closed under suprema of *any* size) applied to the set of all admissible subspaces,
which is nonempty because `⊥` is always admissible. Note what is and is not claimed: the levels exist
as subspaces, ordered by inclusion; nothing here proves they are *distinct* for different `c`, and
nothing computes them for a specific variety.

**Complexification commutes with suprema of any size.** `complexify_iSup`. `ConiveauLattice` gives
the binary case; the general case is genuinely different, because `Submodule.coe_sup` (the coercion of
a binary join is the pointwise *sum*) has no arbitrary-family analogue -- what one gets instead is
`Submodule.iSup_eq_span`, the ℚ-span of the *union*. So the proof has to run `span_induction` over
that union, and the step with content is `span_image_span`: the ℂ-span of the image of a ℚ-span is
the ℂ-span of the image, where ℚ-coefficients become ℂ-coefficients via `algebraMap ℚ ℂ`. Also in
set-indexed form (`complexify_sSup`). This is what a coniveau *filtration* would need: a greatest
element at each level requires suprema over whole families of admissible subspaces, not pairs.

**The degree bound.** `two_mul_le_of_hasHodgeConiveau`: a **nonzero** rational subspace of Hodge
coniveau `≥ c` cannot occur in degree `k < 2c`. This is the shape constraint Grothendieck records
— the Hodge coniveau of a class in `H^k` is at most `k / 2`. It follows from the collapse above plus
injectivity of complexification: at `k < 2c` the hypothesis forces `H = ⊥`. Note it holds only on
the Hodge side; `HasGeometricConiveau` has no such bound.

**…and the ordinary conjecture sits exactly on that boundary.** It asks about degree `2p` and
coniveau `p`, where `2c = k` exactly — the one point at which the bound stops biting.
`ordinary_index_is_at_the_bound` and `ordinary_coniveau_index_admissible` make that arithmetic
explicit. This is worth stating because the converse would be a trap: phrased at any lower degree,
the conjecture would be vacuous by the degree bound above. It is not, and the reason is this
coincidence rather than an assumption.

## What is *not* established

Three open gaps, named precisely rather than papered over (one more was closed this commit):

1. `clayHodgeFaithful_quasiIso_obligation` — **the sharpest of these, and until the previous commit it
   was missing from this list.** `hodgeFiltration` is `filtrationSubmodule (holDeRhamComparison X) k p`,
   and `filtrationSubmodule` reads `C.toComplex` and nothing else; `ComplexComparison` has four
   fields and none of them says `toComplex` is a quasi-isomorphism. So the development proves that
   *some* filtration behaves as the conjecture needs, not that this filtration *is* the Hodge
   filtration. `filtration_sharpness` makes the dependency a theorem: `F^p = ⊤` exactly when every
   comparison image lands in the truncation's range, so a zero comparison morphism flattens the
   Hodge filtration to the indiscrete one. The gap is the holomorphic Poincaré lemma (plus
   Dolbeault resolution and the Kähler harmonic projection); `EQUIVALENCE.md` §5 gives the paper
   argument, and Mathlib has no complex manifold, no Hodge Laplacian, no elliptic-operator theory.

2. ~~`restriction_from_empty_is_zero_obligation` — the last step needs `freeZ X ⊥` to be a zero
   object, i.e. a colimit over an empty cover. Mathlib has no `IsZero (freeZ …)`.~~ **Closed** in
   `HodgeStatement/EmptyOpenVanishing.lean`: every sieve covers `⊥` vacuously, so a sheaf has a
   subsingleton section set there (via `isSheaf_iff_isSheaf_of_type` and the empty presieve), which
   after sheafification plus the free–forget adjunction makes `Hom(ℤ_⊥, S)` a subsingleton; taking
   `S := ℤ_⊥` gives `𝟙 = 0`, i.e. `IsZero (freeZ X ⊥)`.  So coniveau zero needs purity alone.
   The companion theorem `empty_sieve_not_cover_top_of_nonempty` records that this is a statement about
   emptiness: on a nonempty space the same empty sieve no longer covers `⊤`, so the argument cannot
   be read as "the empty sieve covers everything".
3. `bettiQ_nontrivial_obligation` — nobody here computes `H^k` of a specific variety. Non-vacuity
   is argued structurally (filtration, inhabited domain), not by exhibiting nonzero cohomology.
4. **No geometric Gysin class.** Constructing it needs cup-product, proper pushforward, and a
   cycle-class construction in Betti cohomology. None of that exists in this dependency cone.

## Verification

All of the following was run on Mathlib `fc4f59e` / Lean `v4.36.0`:

```
lake build                       6948 jobs, exit 0, 0 errors
lake build Tests                   built, exit 0
axiom audit on 9 theorems          only {propext, Classical.choice, Quot.sound}
python3 scripts/audit.py           exit 0 -- 10 checks, 0 failures, 0 skipped
python3 scripts/mutation_test.py --with-build
                                  exit 0 -- 10 mutations, 10 fired, 0 missed
```

### Why the checks are shaped the way they are

`scripts/audit.py` is a **state** check, not a build wrapper. It verifies that the five vendored
files are byte-identical to upstream (SHA-256 pinned in the script), that the twenty added modules
are the ones the prose describes, that every identifier cited in this README resolves to a real
declaration, that no `sorry`/`axiom`/`unsafe`/`admit`/`native_decide` appears, and that none of
the v4.31 workarounds survived.

It prints `OK, but N check(s) SKIPPED` when the library is absent, rather than a bare `OK`. A run
that did not exercise every check verified less than a full run and must not look identical to one.

`scripts/mutation_test.py` exists because reading the audit's output and believing it is exactly
the failure mode the audit is meant to catch. Each mutation is applied to a copy of the tree and
the corresponding check must **fire**. One earlier run of a related audit printed `PASS` while
resolving 0 of 25 names, because the assertion was `len(errors) == 0` on a list nothing ever
appended to. A check whose condition is never exercised buys confidence it does not earn.

Two mutations in this file initially did not fire, and both reasons are recorded in the source:
changing a tactic to `simp` did not make the probe provable, and a replacement proof cited a
lemma with the wrong index type. Neither was caught by reading the diff; both were caught by the
mutation test failing to fire.

`scripts/axiom_audit.py` checks a **whitelist** of `{propext, Classical.choice, Quot.sound}`,
not a blacklist of `sorryAx`. A blacklist would let `axiom foo : False` through: the library would
compile, the axiom would be listed, and nothing would be looking for it.

## Build

```bash
lake exe cache get   # or: lake build   (Mathlib from source, ~1h)
lake build
```

## Licence

Apache-2.0. The five upstream modules are © the `hodge-computer` authors, vendored unmodified.
