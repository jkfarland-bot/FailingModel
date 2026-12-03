import Failing

/-! Prints the axioms of the main results. Each should list only `propext`, `Classical.choice`
and `Quot.sound`. Run with `lake env lean Axioms.lean`. -/

-- UFD rung
#print axioms Failing.iopen_failing_model
#print axioms Failing.M_no_sum
#print axioms Failing.Shep.ufd_model_IOpen
-- PID rung
#print axioms Failing.Pid.pid_failing_model
#print axioms Failing.Pid.no_sum
#print axioms Failing.Shep.pid_model_IOpen
-- Shepherdson direction
#print axioms Failing.Shep.open_induction
#print axioms Failing.Shep.iopen_syntactic
