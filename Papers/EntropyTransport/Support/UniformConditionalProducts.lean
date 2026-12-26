import Papers.EntropyTransport.Support.ConditionalLawPowers

open scoped BigOperators Classical

namespace ETBase

noncomputable section

variable {Ω Ξ Z : Type*} [Fintype Ω] [Fintype Ξ]

variable {I : Type*} [Fintype I] {α β : I → Type*}
variable [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]

@[simp] theorem uniformFiniteWeight_pi (x : ∀ i, β i) :
    uniformFiniteWeight (∀ i, β i) x = piWeight (fun i => uniformFiniteWeight (β i)) x := by
  simp [uniformFiniteWeight, piWeight, Fintype.card_pi, Nat.cast_prod]

end

end ETBase
