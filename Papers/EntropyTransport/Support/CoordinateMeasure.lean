import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace ETKernel

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]

theorem measurePreserving_coordinatePair (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : V) (huv : u ≠ v) :
    MeasurePreserving (fun x : V → Ω => (x u, x v))
      (Measure.pi (fun _ : V => μ)) (μ.prod μ) := by
  have hindep : iIndepFun (fun i (x : V → Ω) => x i)
      (Measure.pi (fun _ : V => μ)) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  refine ⟨(measurable_pi_apply u).prodMk (measurable_pi_apply v), ?_⟩
  have hmap := (hindep.indepFun huv).map_prod_eq_prod_map_map
    (measurable_pi_apply u).aemeasurable (measurable_pi_apply v).aemeasurable
  simpa only [(measurePreserving_eval (fun _ : V => μ) u).map_eq,
    (measurePreserving_eval (fun _ : V => μ) v).map_eq] using hmap

theorem aestronglyMeasurable_coordinatePair (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : V) (huv : u ≠ v) {f : Ω × Ω → ℝ}
    (hf : AEStronglyMeasurable f (μ.prod μ)) :
    AEStronglyMeasurable (fun x : V → Ω => f (x u, x v))
      (Measure.pi (fun _ : V => μ)) :=
  hf.comp_quasiMeasurePreserving
    (measurePreserving_coordinatePair μ u v huv).quasiMeasurePreserving

end ETKernel
