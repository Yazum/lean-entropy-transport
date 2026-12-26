import Papers.EntropyTransport.Support.FiniteKernels

open scoped BigOperators
open Matrix

namespace ETKernel

namespace SymmetricKernel

variable {Ω : Type*}

end SymmetricKernel

namespace FiniteProbability

variable {Ω : Type*} [Fintype Ω]

def integral (μ : FiniteProbability Ω) (f : Ω → ℝ) : ℝ :=
  ∑ x, μ.weight x * f x

end FiniteProbability

end ETKernel
