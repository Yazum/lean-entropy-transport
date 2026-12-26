import Papers.EntropyTransport.Support.Pointwise
import Papers.EntropyTransport.Support.FewOrbits
import Papers.EntropyTransport.Support.Transport
import Papers.EntropyTransport.Support.IntegralDecorated
import Papers.EntropyTransport.Support.Defect
import Papers.EntropyTransport.Support.LoadDefect
import Papers.EntropyTransport.Support.Composition
import Papers.EntropyTransport.Support.Replacement

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

#check ETCore.pointwise_iff
#check ETCore.compares_iff_certificate
#check ETCore.Decoration.exists_minimizers
#check ETCore.Decoration.defect
#check ETCore.Decoration.decorated
#check ETCore.Certificate.compose
#check ETCore.Pieces.replace
#check ETCore.Pieces.replace_simple
#check ETCore.Padded.few_orbits
#check ETCore.Factors.balanced_equality

#print axioms ETCore.pointwise_iff
#print axioms ETCore.compares_iff_certificate
#print axioms ETCore.Decoration.exists_minimizers
#print axioms ETCore.Decoration.defect
#print axioms ETCore.Decoration.decorated
#print axioms ETCore.Certificate.compose
#print axioms ETCore.Pieces.replace
#print axioms ETCore.Pieces.replace_simple
#print axioms ETCore.Padded.few_orbits
#print axioms ETCore.Factors.balanced_equality
end
end EntropyTransport
