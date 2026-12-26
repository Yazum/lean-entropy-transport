import Papers.EntropyTransport.KernelTriangle
import Papers.EntropyTransport.KernelDefinite

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore MeasureTheory
namespace Collapse
variable {V Ω : Type} [Fintype V] {G : SimpleGraph V} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem weak_of_holder (e : Edge G) (hh : Holder G μ) : Weak G μ where
  congr _ _ := gauge_congr G
  nonneg h := root_nonneg h.test G
  definite h := gauge_definite e hh h
  scale h := gauge_scale e h
  triangle := triangle e hh

theorem weak_of_collapse (hG : ∀ i, ∃ j, G.Adj i j) (e : Edge G)
    {w : Law (G →g G)} (hw : Certificate w 1)
    {φ : G →g G} (hwφ : 0 < w.val φ) (hφ : Good φ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] : Weak G μ :=
  weak_of_holder e (holder_of_collapse hG e hw hwφ hφ μ)
end Collapse

#print axioms Collapse.weak_of_holder
#print axioms Collapse.weak_of_collapse
end
end EntropyTransport
