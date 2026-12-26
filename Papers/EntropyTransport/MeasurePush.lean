import Papers.EntropyTransport.Support.KernelBridge

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore ETBase MeasureTheory
namespace Switch
variable {A B : Type} [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B]

theorem measure_push (p : Law A) (f : A → B) :
    (p.push f).asFinite.toMeasure = p.asFinite.toMeasure.map f := by
  apply Measure.ext_of_singleton
  intro b
  rw [ETKernel.FiniteProbability.toMeasure_singleton,
    Measure.map_apply (measurable_of_countable f) (measurableSet_singleton b),
    ETKernel.FiniteProbability.toMeasure_eq_sum_dirac]
  change ENNReal.ofReal (∑ a, if f a = b then p.val a else 0) = _
  rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => by split; exact p.nonneg _; exact le_rfl),
    Measure.finsetSum_apply]
  refine sum_congr rfl fun a _ => ?_
  by_cases he : f a = b <;> simp [Measure.dirac_apply,Set.indicator,Law.asFinite,he]
end Switch

#print axioms Switch.measure_push
end
end EntropyTransport
