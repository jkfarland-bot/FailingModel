module

public import Failing.Triage.DeletionTransfer

@[expose] public section

/-! Prints the axioms of the deletion transfer (Lemma D of the conjecture-triage note, 31 Dec 2026).
Each should list only `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean verification/TriageAxioms.lean`. -/

#print axioms Failing.Triage.cnt_unbounded
#print axioms Failing.Triage.fails_at
#print axioms Failing.Triage.fails_infinitely
#print axioms Failing.Triage.deleted_density
#print axioms Failing.Triage.class_share
#print axioms Failing.Triage.deletion_transfer
