import Papers.EntropyTransport.Support.FiniteDecorated
import Papers.EntropyTransport.Support.ProductSamplingMeasure

open scoped Classical
open MeasureTheory ProbabilityTheory Filter

namespace ETCore
noncomputable section

variable {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}
variable {X : V → Type} [∀ i, MeasurableSpace (X i)] {ν : ∀ i, Measure (X i)}

theorem pair_preserving (ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (ν i)]
    {i j : V} (h : i ≠ j) :
    MeasurePreserving (fun x : ∀ i, X i => (x i, x j)) (Measure.pi ν) ((ν i).prod (ν j)) := by
  refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), ?_⟩
  have hi := (iIndepFun_pi (μ := ν) (X := fun _ => id)
    (fun _ => aemeasurable_id)).indepFun h
  have hm := hi.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable
  simpa only [id_eq, (measurePreserving_eval ν _).map_eq] using hm

namespace Factors

structure Admissible (A : Factors G X) (ν : ∀ i, Measure (X i)) : Prop where
  nonneg : A.Nonnegative
  vertex_meas : ∀ i, AEStronglyMeasurable (A.vertex i) (ν i)
  kernel_meas : ∀ i j (e : G.Adj i j),
    AEStronglyMeasurable (fun z : X i × X j => A.kernel i j e z.1 z.2) ((ν i).prod (ν j))
  vertex_bound : ∀ i, ∃ b, ∀ a, A.vertex i a ≤ b
  kernel_bound : ∀ i j (e : G.Adj i j), ∃ b, ∀ a d, A.kernel i j e a d ≤ b

def integral (A : Factors G X) (ν : ∀ i, Measure (X i)) : ℝ :=
  ∫ x, A.weight x ∂Measure.pi ν

variable {A : Factors G X}

theorem Admissible.weight_bound (ha : A.Admissible ν) :
    ∃ B, ∀ x, |A.weight x| ≤ B := by
  choose v hv using ha.vertex_bound
  choose k hk using ha.kernel_bound
  refine ⟨(∏ i, v i) * ∏ e : Edge G, k _ _ e.adj, fun x => ?_⟩
  rw [abs_of_nonneg (ha.nonneg.weight x)]
  have hl := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => ha.nonneg.1 i (x i)) (fun i _ => hv i (x i))
  have hr := Finset.prod_le_prod (s := Finset.univ)
    (fun (e : Edge G) _ => ha.nonneg.2 _ _ e.adj (x e.src) (x e.dst))
    (fun e _ => hk _ _ e.adj _ _)
  exact mul_le_mul hl hr (Finset.prod_nonneg fun e _ => ha.nonneg.2 _ _ e.adj _ _)
    ((Finset.prod_nonneg fun i _ => ha.nonneg.1 i _).trans hl)

variable [∀ i, IsProbabilityMeasure (ν i)]

theorem Admissible.along {φ : F →g G} {B : Factors F (fun i => X (φ i))}
    (hb : B.Admissible (fun i => ν (φ i))) :
    AEStronglyMeasurable (fun x : ∀ i, X i => B.weight (fun u => x (φ u))) (Measure.pi ν) := by
  refine AEStronglyMeasurable.mul (Finset.aestronglyMeasurable_fun_prod _ ?_)
    (Finset.aestronglyMeasurable_fun_prod _ ?_)
  · exact fun i _ => (hb.vertex_meas i).comp_measurePreserving (measurePreserving_eval ν (φ i))
  · exact fun e _ => (hb.kernel_meas _ _ e.adj).comp_measurePreserving
      (pair_preserving ν (φ.map_adj e.adj).ne)

theorem Admissible.integrable (ha : A.Admissible ν) : Integrable A.weight (Measure.pi ν) := by
  obtain ⟨B, hb⟩ := ha.weight_bound
  have hm : AEStronglyMeasurable A.weight (Measure.pi ν) :=
    Admissible.along (φ := (SimpleGraph.Hom.id : G →g G)) (ν := ν) (B := A) ha
  exact (integrable_const B).mono' hm (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact hb x)

end Factors

namespace Decoration

variable {w : Law (F →g G)} {D : Decoration w X} {c : ℝ}

theorem combined_bound (hc : 0 ≤ c)
    (h : ∀ φ, (D φ).Admissible (fun u => ν (φ.val u))) :
    ∃ B, ∀ x, |D.combined c x| ≤ B := by
  choose b hb using fun φ => (h φ).weight_bound
  refine ⟨∏ φ : w.Atoms, (b φ) ^ (w.val φ.val / c), fun x => ?_⟩
  unfold combined
  rw [abs_of_nonneg (Finset.prod_nonneg fun φ _ =>
    Real.rpow_nonneg ((h φ).nonneg.weight _) _)]
  refine Finset.prod_le_prod (fun φ _ => Real.rpow_nonneg ((h φ).nonneg.weight _) _)
    (fun φ _ => Real.rpow_le_rpow ((h φ).nonneg.weight _) ?_ (div_nonneg φ.property.le hc))
  exact (le_abs_self _).trans (hb φ _)

theorem combined_integrable [∀ i, IsProbabilityMeasure (ν i)] (hc : 0 ≤ c)
    (h : ∀ φ, (D φ).Admissible (fun u => ν (φ.val u))) :
    Integrable (D.combined c) (Measure.pi ν) := by
  obtain ⟨B, hb⟩ := combined_bound hc h
  have hm : AEStronglyMeasurable (D.combined c) (Measure.pi ν) := by
    refine Finset.aestronglyMeasurable_fun_prod _ fun φ _ => ?_
    have ha := Factors.Admissible.along (φ := φ.val) (ν := ν) (h φ)
    exact (ha.aemeasurable.pow_const _).aestronglyMeasurable
  exact (integrable_const B).mono' hm (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact hb x)

end Decoration
end
end ETCore
