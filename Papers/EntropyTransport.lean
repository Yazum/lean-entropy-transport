import Papers.EntropyTransport.Balanced
import Papers.EntropyTransport.Criteria
import Papers.EntropyTransport.Equality
import Papers.EntropyTransport.FewOrbits
import Papers.EntropyTransport.ForestTheorem
import Papers.EntropyTransport.SelfTransport
import Papers.EntropyTransport.SupportOrbits
import Papers.EntropyTransport.UniformPieces

/-! # Graph Homomorphism Inequalities via Entropy and Transport

For each principal result check both the statement and the kernel dependencies.
-/

namespace EntropyTransport

#check criteria
#print axioms criteria

#check ETCore.pointwise_iff
#print axioms ETCore.pointwise_iff

#check ETCore.type_card_bounds
#print axioms ETCore.type_card_bounds

#check ETCore.type_probability_bounds
#print axioms ETCore.type_probability_bounds

#check log_order_lower
#print axioms log_order_lower

#check few_orbit_failure
#print axioms few_orbit_failure

#check ETCore.transport
#print axioms ETCore.transport

#check colored_iff
#print axioms colored_iff

#check ETCore.EdgeTables.Compatible.type_realization
#print axioms ETCore.EdgeTables.Compatible.type_realization

#check balanced_average
#print axioms balanced_average

#check ETCore.Certificate.compose
#print axioms ETCore.Certificate.compose

#check colored_compose
#print axioms colored_compose

#check ETCore.Decoration.exists_minimizers
#print axioms ETCore.Decoration.exists_minimizers

#check ETCore.Decoration.defect
#print axioms ETCore.Decoration.defect

#check ETCore.Decoration.decorated
#print axioms ETCore.Decoration.decorated

#check independent_equality
#print axioms independent_equality

#check ETCore.Pieces.replace
#print axioms ETCore.Pieces.replace

#check ETCore.Pieces.replace_simple
#print axioms ETCore.Pieces.replace_simple

#check Assembly.source_iso
#print axioms Assembly.source_iso

#check Assembly.compare
#print axioms Assembly.compare

#check Switch.determines_iff
#print axioms Switch.determines_iff

#check Switch.witnesses
#print axioms Switch.witnesses

#check Switch.separates_maximum
#print axioms Switch.separates_maximum

#check Switch.separates_average
#print axioms Switch.separates_average

#check Pins.support_orbits
#print axioms Pins.support_orbits

#check Collapse.concentration
#print axioms Collapse.concentration

#check Collapse.edge_uniform
#print axioms Collapse.edge_uniform

#check Collapse.holder_of_collapse
#print axioms Collapse.holder_of_collapse

#check Collapse.rectangular
#print axioms Collapse.rectangular

#check Collapse.weakly_norming_iff
#print axioms Collapse.weakly_norming_iff

end EntropyTransport
