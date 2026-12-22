import ErdosRogers.Main
import ErdosRogers.Sanity

/-! Prints the definitions behind the theorems, and the axioms used. -/

open ErdosRogers

#check @theorem_1_1
#check @theorem_1_2
#print Theorem_1_1
#print Theorem_1_2
#print axioms theorem_1_1
#print axioms theorem_1_2
#print axioms exponent_equipartite
#print axioms depth_completeGraph
#print axioms DGraph.f_isGreatest
#print axioms DGraph.fInd_isGreatest
#print axioms DGraph.contains_of_blowup_contains
#print axioms graphF_isGreatest
#print axioms graphFInd_isGreatest
