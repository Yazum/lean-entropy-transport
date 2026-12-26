import Papers.EntropyTransport.Support.FiniteKernels
import Mathlib.Logic.Equiv.Prod
import Papers.EntropyTransport.Support.FinitePositivity
import Mathlib.Analysis.Matrix.Order

open scoped BigOperators Classical

namespace ETKernel

namespace SymmetricKernel

variable {Ω : Type*}

end SymmetricKernel

namespace FiniteProbability

variable {Ω : Type*} [Fintype Ω]

noncomputable def power (μ : FiniteProbability Ω) (I : Type*) [Fintype I] :
    FiniteProbability (I → Ω) where
  weight x := ∏ i, μ.weight (x i)
  nonneg x := Finset.prod_nonneg fun i _ => μ.nonneg (x i)
  total := by
    rw [← Fintype.prod_sum]
    simp only [μ.total, Finset.prod_const_one]

@[simp] theorem power_weight (μ : FiniteProbability Ω) (I : Type*) [Fintype I]
    (x : I → Ω) : (μ.power I).weight x = ∏ i, μ.weight (x i) := rfl

end FiniteProbability

end ETKernel
