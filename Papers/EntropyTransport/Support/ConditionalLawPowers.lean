import Papers.EntropyTransport.Support.MarginalRelativeEntropy
import Papers.EntropyTransport.Support.ConditionalEntropyInequalities

open scoped BigOperators Classical

namespace ETBase

noncomputable section

variable {J : Type*} [Fintype J]
variable {β γ : J → Type*} [∀ j, Fintype (β j)] [∀ j, Fintype (γ j)]

def piWeight (w : ∀ j, β j → ℝ) (x : ∀ j, β j) : ℝ := ∏ j, w j (x j)

@[simp] theorem sum_piWeight (w : ∀ j, β j → ℝ) :
    ∑ x, piWeight w x = ∏ j, ∑ x, w j x := by
  exact (Fintype.prod_sum w).symm

variable {Ω Ξ I : Type*} [Fintype Ω] [Fintype Ξ]
variable {α : I → Type*} [∀ i, Fintype (α i)]

end

end ETBase
