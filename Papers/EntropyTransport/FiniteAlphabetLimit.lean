import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Compactness.Compact

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open MeasureTheory Filter
open scoped Topology
namespace Switch

variable {D : Type} [Fintype D] [MeasurableSpace D] [TopologicalSpace D] [DiscreteTopology D]
  {P : ∀ J : Finset ℕ, Measure (J → D)}

theorem cylinder_sigma (hp : IsProjectiveMeasureFamily (α := fun _ : ℕ => D) P)
    [∀ J, IsProbabilityMeasure (P J)] : (projectiveFamilyContent hp).IsSigmaSubadditive := by
  refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum
    isSetRing_measurableCylinders (fun f hf hu hd => ?_)
  refine addContent_iUnion_eq_sum_of_tendsto_zero isSetRing_measurableCylinders
    (projectiveFamilyContent hp) (fun _ _ => projectiveFamilyContent_ne_top _) ?_ hf hu hd
  intro s hs ha he
  have hclosed (n : ℕ) : IsClosed (s n) := by
    obtain ⟨J,S,_,h⟩ := (mem_measurableCylinders _).mp (hs n)
    rw [h,cylinder]
    exact (Set.toFinite S).isClosed.preimage (continuous_pi fun _ => continuous_apply _)
  have hz : ∃ n, s n = ∅ := by
    by_contra! hn
    have hh := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s
      (fun i => ha (Nat.le_succ i)) hn
      (hclosed 0).isCompact hclosed
    exact hh.ne_empty he
  obtain ⟨n,hn⟩ := hz
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with i hi
  have hnil : s i = ∅ := Set.eq_empty_of_subset_empty ((ha hi).trans hn.le)
  simp [hnil]

theorem infinite_law (hp : IsProjectiveMeasureFamily (α := fun _ : ℕ => D) P)
    [∀ J, IsProbabilityMeasure (P J)] :
    ∃ μ : Measure (ℕ → D), IsProbabilityMeasure μ ∧
      IsProjectiveLimit (α := fun _ : ℕ => D) μ P := by
  let μ := (projectiveFamilyContent hp).measure isSetSemiring_measurableCylinders
    generateFrom_measurableCylinders.ge (cylinder_sigma hp)
  have he : IsProjectiveLimit (α := fun _ : ℕ => D) μ P := by
    intro I
    ext s hs
    rw [Measure.map_apply (measurable_restrict I) hs]
    unfold μ
    rw [AddContent.measure_eq,← cylinder,projectiveFamilyContent_cylinder hp hs]
    · exact generateFrom_measurableCylinders.symm
    · exact cylinder_mem_measurableCylinders _ _ hs
  exact ⟨μ,he.isProbabilityMeasure,he⟩
end Switch

#print axioms Switch.infinite_law
end
end EntropyTransport
