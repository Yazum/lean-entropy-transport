import Papers.EntropyTransport.Support.ScopeProducts
import Papers.EntropyTransport.Support.PointwiseSufficiency
import Papers.EntropyTransport.Support.UniformConditionalProducts

open scoped Classical
open ETBase

namespace ETCore
noncomputable section

namespace Law

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem uniform_independent {I : Type} [Fintype I] (X : I → Type)
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] :
    uniform (∀ i, X i) = independent (fun i => uniform (X i)) :=
  Subtype.ext (funext uniformFiniteWeight_pi)

end Law

namespace Scopes
variable {V : Type} [Fintype V] {s : Finset (Finset V)}
    {X : V → Type} [∀ i, Fintype (X i)] {p q : Joint X}

end Scopes
end
end ETCore
