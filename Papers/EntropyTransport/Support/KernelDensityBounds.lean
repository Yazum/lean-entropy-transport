import Papers.EntropyTransport.Support.KernelDensity
import Papers.EntropyTransport.Support.CoordinateMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

open MeasureTheory
open scoped BigOperators Classical

namespace ETKernel

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]

theorem aestronglyMeasurable_edgeValue (H : SimpleGraph V) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (K : SymmetricKernel Ω)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (e : Sym2 V) (he : e ∈ H.edgeFinset) :
    AEStronglyMeasurable (fun x : V → Ω => K.edgeValue x e) (Measure.pi (fun _ : V => μ)) := by
  induction e using Sym2.inductionOn with
  | hf u v =>
    have huv : u ≠ v := H.ne_of_adj (by simpa using he)
    exact aestronglyMeasurable_coordinatePair μ u v huv hK

theorem aestronglyMeasurable_edgeProduct (H : SimpleGraph V) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (K : SymmetricKernel Ω)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ)) :
    AEStronglyMeasurable (fun x : V → Ω => ∏ e ∈ H.edgeFinset, K.edgeValue x e)
      (Measure.pi (fun _ : V => μ)) :=
  H.edgeFinset.aestronglyMeasurable_fun_prod (fun e he =>
    aestronglyMeasurable_edgeValue H μ K hK e he)

end ETKernel
