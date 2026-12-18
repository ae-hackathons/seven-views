import NineResult
import NineCoverage
import NineReduction
import Bounds
import Chains
import Fourteen
import Minors
import Connectivity
import Parity
import Renyi

open Tomography

#print axioms Tomography.renyi

-- Two opposite diagonals of a unit square agree on both axes.
private def a : Finset Point := {(0, 0), (1, 1)}
private def b : Finset Point := {(0, 1), (1, 0)}

example : xray a (1, 0) 0 = xray b (1, 0) 0 := by decide
example : xray a (0, 1) (-1) = xray b (0, 1) (-1) := by decide
example : xray a (1, 1) 0 ≠ xray b (1, 1) 0 := by decide

#print axioms Tomography.remaining_cases
#print axioms Tomography.twenty_of_two_rows

#print axioms Tomography.Cut.bound
#print axioms Tomography.four_connected
#print axioms Tomography.sixteen_split
#print axioms Tomography.sixteen_hulls
#print axioms Tomography.eighteen_split
#print axioms Tomography.eighteen_hulls
#print axioms Tomography.forced_odd
#print axioms Tomography.outside_starts
#print axioms Tomography.sweep_strict
#print axioms Tomography.minor_system
#print axioms Tomography.binary_obstruction

#print axioms Tomography.Audit.no_chains
#print axioms Tomography.Audit.no_fourteen
#print axioms Tomography.Audit.no_sixteen_polygon
#check Tomography.Audit.no_chains
#check Tomography.Audit.no_sixteen_polygon

#print axioms Tomography.ten_exists
#print axioms Tomography.ambiguity_support

#print axioms Tomography.nine_cases
#print axioms Tomography.Nine.four_shifts
#print axioms Tomography.Nine.no_listed_pair
#print axioms Tomography.Nine.Generate.no_generated
#print axioms Tomography.Nine.no_projection_table
