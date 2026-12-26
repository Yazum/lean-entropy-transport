import Papers.EntropyTransport.Support.KernelDensityBounds
import Papers.EntropyTransport.Support.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory
open scoped BigOperators Classical

namespace ETKernel

namespace SymmetricKernel

variable {Ω Ξ V : Type*}

def pullback (K : SymmetricKernel Ξ) (f : Ω → Ξ) : SymmetricKernel Ω where
  val x y := K (f x) (f y)
  symm x y := K.symm (f x) (f y)

@[simp] theorem edgeValue_pullback (K : SymmetricKernel Ξ) (f : Ω → Ξ)
    (x : V → Ω) (e : Sym2 V) :
    (K.pullback f).edgeValue x e = K.edgeValue (fun v => f (x v)) e := by
  induction e using Sym2.inductionOn with
  | hf u v => rfl

end SymmetricKernel

variable {Ω Ξ V : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

theorem kernelDensity_pullback [Fintype V] (H : SimpleGraph V)
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → Ξ} (hf : MeasurePreserving f μ ν) (K : SymmetricKernel Ξ)
    (hK : AEStronglyMeasurable (fun z : Ξ × Ξ => K z.1 z.2) (ν.prod ν)) :
    kernelDensity H μ (K.pullback f) = kernelDensity H ν K := by
  have hpi := measurePreserving_pi (fun _ : V => μ) (fun _ : V => ν) (fun _ => hf)
  have hmap : AEStronglyMeasurable (fun x : V → Ξ => ∏ e ∈ H.edgeFinset, K.edgeValue x e)
      ((Measure.pi (fun _ : V => μ)).map (fun x v => f (x v))) := by
    rw [hpi.map_eq]
    exact aestronglyMeasurable_edgeProduct H ν K hK
  simpa only [kernelDensity, SymmetricKernel.edgeValue_pullback, hpi.map_eq] using
    (integral_map hpi.measurable.aemeasurable hmap).symm

theorem kernelDensity_pullback_finite [Fintype V] [Fintype Ξ] [MeasurableSingletonClass Ξ]
    (H : SimpleGraph V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : FiniteProbability Ξ) {f : Ω → Ξ} (hf : MeasurePreserving f μ ν.toMeasure)
    (K : SymmetricKernel Ξ) :
    kernelDensity H μ (K.pullback f) = finiteDensity H ν K := by
  rw [kernelDensity_pullback H μ ν.toMeasure hf K
    (measurable_of_countable _).aestronglyMeasurable, kernelDensity_toMeasure]

end ETKernel
