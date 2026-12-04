# Additions relative to `hodge-computer/statement`

Upstream: commit `f65f5af` (2026-12-02), Apache-2.0, Mathlib `fc4f59e` / Lean `v4.36.0`.

## Vendored unmodified

`ProjectiveVariety.lean`, `HolomorphicDeRham.lean`, `BettiCohomology.lean`, `Statement.lean`,
`SanityChecks.lean` — byte-identical to upstream.

## Added: 19 modules

Grouped by what they establish, not by file name:

**Filtration and components** — `HodgeComponentBasic`, `HodgeComponentVanishing`.
Termination of the filtration, `H^{p,q} ⊆ F^p`, pure-type consequences.

**Coniveau structure** — `ConiveauTrivial`, `ConiveauMono`, `ConiveauTextbook`, `ConiveauLattice`,
`ConiveauMeet`, `ConiveauAsymmetry`, `ConiveauUnconditional`, `ConiveauVanishingComplexify`.
Monotonicity, closure under join and meet, the `(2p,p)` bridge to `H^{p,p}`, the unconditional
`k < c` case.

**Coefficient field** — `CoefficientInjectivity`. `bettiToComplex` injective,
`complexify H = ⊥ ↔ H = ⊥`.

**Statement equivalence and non-vacuity** — `OrdinaryForms`, `VacuityAudit`, `DomainInhabited`.
The two wordings agree; subsingleton cohomology makes the hypothesis trivially satisfied; the domain
is inhabited.

**Cycle classes** — `CycleClassPinned`, `CycleClassLinear`, `SpanSingleton`, `OrdinarySingleClass`.
The easy direction proved; the negative result that the properties cannot pin the map.

**Excision and emptiness** — `EmptyComplement`.

**Entry point** — `Faithful`. Re-exports and ties the above to the two conjectures.

## Added: `Tests/`

Self-contained: does not import any external problem registry. Checks the faithful statement's
identity, non-vacuity, and axiom footprint, with a negative control that must fail.

## Changed relative to the v4.31 port

The previous port ran on Mathlib `v4.31.0` and needed four compatibility shims plus three
file-level transparency options:

| Workaround | Status on 4.36 |
|---|---|
| `Vendored/Topology/Projectivization` (module absent in 4.31) | **not needed** — present upstream |
| `Vendored/LinearAlgebra/AlternatingApply` (`IsSMulApply`/`IsAddApply` instances) | **not needed** — `LinearAlgebra/Alternating/Basic` supplies them |
| `Vendored/RingTheory/HomogeneousSmul` (`eval_smul`) | **not needed** — present in `MvPolynomial/Homogeneous` |
| `Vendored/Homology/StupidTruncIncl` (`ιStupidTrunc` at 319 lines) | **not needed** — upstream is complete |
| `set_option backward.defeqAttrib.useBackward` | **removed** |
| `set_option backward.isDefEq.respectTransparency false` | **removed** |
| `attribute [local reducible] TopCat.Sheaf` | **removed** |

In 4.36 `TopCat.Sheaf` is a `nonrec abbrev` (reducible) and the definitions upstream marks
`@[implicit_reducible]` are marked, so the `rfl` proofs upstream relies on work without any option.
All seven workarounds are gone; the source is upstream's plus our 19 modules.
