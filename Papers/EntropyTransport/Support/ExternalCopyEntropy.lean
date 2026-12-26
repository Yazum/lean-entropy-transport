import Papers.EntropyTransport.Support.ConditionalEntropy
import Papers.EntropyTransport.Support.UniformFiniteProducts
import Papers.EntropyTransport.Support.ExternalEntropyIdentities

open scoped BigOperators Classical

namespace ETBase

noncomputable section

variable {Ω Ξ Z T : Type*} [Fintype Ω] [Fintype Ξ] [Fintype Z] [Fintype T]

omit [Fintype Ξ] in
theorem finitePushforward_eq_of_agree_on_support (w : Ω → ℝ)
    (X Y : Ω → Ξ) (h : ∀ x, w x ≠ 0 → X x = Y x) :
    finitePushforward w X = finitePushforward w Y := by
  funext y
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : w x = 0
  · simp only [hx, ite_self]
  · rw [h x hx]

end
end ETBase
