import HodgeStatement.Faithful

/-!
# Axiom audit input

Nine declarations spanning the whole dependency cone: the entry point, the `(2p,p)` bridge, the
coefficient-injection result, the unconditional case, the cycle-class easy direction, domain
inhabitation, the form equivalence, and one trivial lemma.  `scripts/axiom_audit.py` parses the
output and requires that only `propext`, `Classical.choice` and `Quot.sound` appear.
-/

open HodgeStatement HodgeStatement.Faithful

#print axioms clayHodgeFaithful_of_grothendieck
#print axioms hasHodgeConiveau_two_mul_iff
#print axioms bettiToComplex_injective
#print axioms complexify_eq_bot_iff
#print axioms generalizedHodgeConjecture_of_lt_unconditional
#print axioms hodgeConjecture_holds_for_cycleClasses
#print axioms smoothProjectiveVariety_zero_zero_inhabited
#print axioms ordinaryHodgeConjecture_iff_coniveauForm
#print axioms complexify_bot