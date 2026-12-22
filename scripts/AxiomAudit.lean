module

public import IntegralARC
public import Solution

/-! Axiom report for the Challenge theorems. Run with `python3 scripts/audit_axioms.py`,
which takes the report in a non-module copy of this file. -/

@[expose] public section

#print axioms IntegralARC.Challenge.integralAugmentedRefutation
#print axioms IntegralARC.Challenge.commRingRefutation
#print axioms IntegralARC.Challenge.finiteFieldRefutation
#print axioms IntegralARC.Challenge.symmetricTachikawaRefutation
