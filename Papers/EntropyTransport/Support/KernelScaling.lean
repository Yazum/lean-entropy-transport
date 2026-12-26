import Papers.EntropyTransport.Support.KernelDensity
import Papers.EntropyTransport.Support.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory
open scoped BigOperators Classical ENNReal

namespace ETKernel

namespace SymmetricKernel

variable {Ω : Type*}

end SymmetricKernel

variable {Ω V : Type*} [MeasurableSpace Ω]

theorem kernelDensity_scale [Fintype V] (H : SimpleGraph V) (μ : Measure Ω)
    (K : SymmetricKernel Ω) (c : ℝ) :
    kernelDensity H μ (K.scale c) = c ^ H.edgeSet.ncard * kernelDensity H μ K := by
  simp only [kernelDensity, SymmetricKernel.edgeValue_scale, Finset.prod_mul_distrib,
    Finset.prod_const, integral_const_mul]
  rw [show H.edgeFinset.card = H.edgeSet.ncard from
    (Set.ncard_eq_toFinset_card' H.edgeSet).symm]

section Probability

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

end Probability

end ETKernel
