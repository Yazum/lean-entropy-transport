import Papers.EntropyTransport.Support.FiniteMeasure
import Papers.EntropyTransport.Support.FinitePowers
import Mathlib.MeasureTheory.Constructions.Pi

open scoped BigOperators Classical
open MeasureTheory

namespace ETKernel

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]

noncomputable def kernelDensity (H : SimpleGraph V) (μ : Measure Ω)
    (K : SymmetricKernel Ω) : ℝ :=
  ∫ x : V → Ω, ∏ e ∈ H.edgeFinset, K.edgeValue x e ∂Measure.pi (fun _ : V => μ)

@[simp] theorem kernelDensity_const (H : SimpleGraph V) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (c : ℝ) :
    kernelDensity H μ (SymmetricKernel.const c) = c ^ H.edgeSet.ncard := by
  simp only [kernelDensity, SymmetricKernel.edgeValue_const, Finset.prod_const]
  rw [show H.edgeFinset.card = H.edgeSet.ncard from
    (Set.ncard_eq_toFinset_card' H.edgeSet).symm]
  simp

namespace FiniteProbability

variable [Fintype Ω] [MeasurableSingletonClass Ω]

theorem toMeasure_power (μ : FiniteProbability Ω) (I : Type*) [Fintype I] :
    (μ.power I).toMeasure = Measure.pi (fun _ : I => μ.toMeasure) := by
  apply Measure.ext_of_singleton
  intro x
  rw [(μ.power I).toMeasure_singleton, power_weight, Measure.pi_singleton]
  simp only [μ.toMeasure_singleton]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => μ.nonneg (x i))

end FiniteProbability

theorem kernelDensity_toMeasure [Fintype Ω] [MeasurableSingletonClass Ω]
    (H : SimpleGraph V) (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    kernelDensity H μ.toMeasure K = finiteDensity H μ K := by
  unfold kernelDensity
  rw [← μ.toMeasure_power V, (μ.power V).integral_toMeasure]
  rfl

end ETKernel
