import Papers.EntropyTransport.Support.FinitePositivity
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Measure.Prod

open scoped BigOperators Classical
open MeasureTheory

namespace ETKernel
namespace FiniteProbability

variable {Ω Λ : Type*} [Fintype Ω]

noncomputable def toPMF (μ : FiniteProbability Ω) : PMF Ω :=
  PMF.ofFintype (fun x => ENNReal.ofReal (μ.weight x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => μ.nonneg x), μ.total]
    exact ENNReal.ofReal_one)

@[simp] theorem toPMF_apply (μ : FiniteProbability Ω) (x : Ω) :
    μ.toPMF x = ENNReal.ofReal (μ.weight x) := rfl

noncomputable def toMeasure [MeasurableSpace Ω] (μ : FiniteProbability Ω) : Measure Ω :=
  μ.toPMF.toMeasure

instance toMeasure_isProbabilityMeasure [MeasurableSpace Ω] (μ : FiniteProbability Ω) :
    IsProbabilityMeasure μ.toMeasure := by
  change IsProbabilityMeasure μ.toPMF.toMeasure
  infer_instance

section Discrete

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

@[simp] theorem toMeasure_singleton (μ : FiniteProbability Ω) (x : Ω) :
    μ.toMeasure {x} = ENNReal.ofReal (μ.weight x) := by
  exact μ.toPMF.toMeasure_apply_singleton x (measurableSet_singleton x)

theorem toMeasure_eq_sum_dirac (μ : FiniteProbability Ω) :
    μ.toMeasure = ∑ x, ENNReal.ofReal (μ.weight x) • Measure.dirac x := by
  simpa only [Measure.sum_fintype, μ.toMeasure_singleton] using
    (Measure.sum_smul_dirac μ.toMeasure).symm

theorem integral_toMeasure (μ : FiniteProbability Ω) (f : Ω → ℝ) :
    ∫ x, f x ∂μ.toMeasure = μ.integral f := by
  simp only [toMeasure, PMF.integral_eq_sum, toPMF_apply,
    ENNReal.toReal_ofReal (μ.nonneg _), smul_eq_mul, integral]

section Product

variable [Fintype Λ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ]

end Product

end Discrete

end FiniteProbability

end ETKernel
