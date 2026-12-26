import Papers.EntropyTransport.Support.Sampling

open scoped Classical Topology
open Filter MeasureTheory ETBase

namespace ETCore.Sampling
noncomputable section

variable {I J Ω : Type} [Fintype I] [Fintype J] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {f : (I → Ω) → ℝ} {B : ℝ}

abbrev samples (μ : Measure Ω) (I : Type) [Fintype I] := Measure.pi (fun _ : I => μ)

def pair (f : (I → Ω) → ℝ) (p : (I ↪ J) × (I ↪ J)) (x : J → Ω) :=
  f (x ∘ p.1) * f (x ∘ p.2)

theorem pair_integrable (hf : Integrable f (samples μ I)) (hb : ∀ x, |f x| ≤ B)
    (p : (I ↪ J) × (I ↪ J)) : Integrable (pair f p) (samples μ J) := by
  have hi (g : I ↪ J) : Integrable (fun x : J → Ω => f (x ∘ g)) (samples μ J) :=
    ((sampling_measurePreserving_injection μ g).integrable_comp hf.aestronglyMeasurable).mpr hf
  exact (hi p.2).bdd_mul (hi p.1).aestronglyMeasurable
    (c := B) (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb _)

theorem pair_bound (hf : Integrable f (samples μ I)) (hb : ∀ x, |f x| ≤ B)
    (hz : ∫ x, f x ∂samples μ I = 0) (p : (I ↪ J) × (I ↪ J)) :
    (∫ x, pair f p x ∂samples μ J) ≤
      if Disjoint (Set.range p.1) (Set.range p.2) then 0 else B^2 := by
  split_ifs with h
  · exact (sampling_integral_mul_disjoint μ p.1 p.2 h f f hf hf).trans_le
      (by rw [hz, zero_mul])
  · have hi : pair f p ≤ (fun _ => B^2) := by
      intro x
      refine (le_abs_self _).trans ?_
      rw [pair, abs_mul, pow_two]
      exact mul_le_mul (hb _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (hb (x ∘ p.1)))
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (pair_integrable hf hb p) (integrable_const _) hi

theorem count_overlap (I J : Type) [Fintype I] [Fintype J] (b : ℝ) :
    (∑ p : (I ↪ J) × (I ↪ J), if Disjoint (Set.range p.1) (Set.range p.2) then 0 else b) =
      ((Fintype.card (I ↪ J) : ℝ) ^ 2 - Fintype.card (I ⊕ I ↪ J)) * b := by
  let P := (I ↪ J) × (I ↪ J)
  let good (p : P) := Disjoint (Set.range p.1) (Set.range p.2)
  have hc := Fintype.sum_subtype_add_sum_subtype good (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hc
  have hg : Fintype.card {p : P // good p} = Fintype.card (I ⊕ I ↪ J) :=
    (Fintype.card_congr
      (Equiv.sumEmbeddingEquivProdEmbeddingDisjoint (α := I) (β := I) (γ := J))).symm
  have hp : (Fintype.card P : ℝ) = (Fintype.card (I ↪ J) : ℝ)^2 := by
    rw [Fintype.card_prod, Nat.cast_mul, sq]
  rw [hg, hp] at hc
  change (∑ p : P, if good p then 0 else b) = _
  rw [← Fintype.sum_subtype_add_sum_subtype good (fun p => if good p then 0 else b),
    ← eq_sub_of_add_eq' hc]
  have hy (p : {p : P // good p}) : (if good p.val then (0 : ℝ) else b) = 0 := if_pos p.property
  have hn (p : {p : P // ¬good p}) : (if good p.val then (0 : ℝ) else b) = b := if_neg p.property
  simp only [hy, hn, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [MeasurableSpace Ω] in
theorem distinct_sq (f : (I → Ω) → ℝ) (x : J → Ω) :
    distinct f x ^ 2 = (∑ p : (I ↪ J) × (I ↪ J), pair f p x) /
      ((Fintype.card J : ℝ) ^ Fintype.card I) ^ 2 := by
  rw [distinct, div_pow, pow_two (∑ a : I ↪ J, f (x ∘ a)), Fintype.sum_mul_sum,
    Fintype.sum_prod_type]
  rfl

theorem square_integrable (hf : Integrable f (samples μ I)) (hb : ∀ x, |f x| ≤ B) :
    Integrable (fun x : J → Ω => distinct f x ^ 2) (samples μ J) := by
  simp_rw [distinct_sq]
  exact (integrable_finsetSum _ (fun p _ => pair_integrable hf hb p)).div_const _

theorem second_moment (hf : Integrable f (samples μ I)) (hb : ∀ x, |f x| ≤ B)
    (hz : ∫ x, f x ∂samples μ I = 0) (J : Type) [Fintype J] :
    (∫ x, distinct f x ^ 2 ∂samples μ J) ≤
      (embeddingFraction I J ^ 2 - embeddingFraction (I ⊕ I) J) * B^2 := by
  simp_rw [distinct_sq]
  rw [integral_div, integral_finsetSum _ (fun p _ => pair_integrable hf hb p)]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun p _ => pair_bound hf hb hz p))
    (sq_nonneg _)).trans_eq ?_
  rw [count_overlap, embeddingFraction, embeddingFraction, Fintype.card_sum, pow_add,
    ← sq, div_pow, ← sub_div, mul_div_right_comm]

theorem second_tendsto (hf : Integrable f (samples μ I)) (hb : ∀ x, |f x| ≤ B)
    (hz : ∫ x, f x ∂samples μ I = 0) :
    Tendsto (fun n : ℕ => ∫ x, distinct f x ^ 2 ∂samples μ (Fin (n+1))) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun _ => second_moment hf hb hz _) ?_
  simpa only [one_pow, sub_self, zero_mul] using
    (((tendsto_embeddingFraction I).pow 2).sub
      (tendsto_embeddingFraction (I ⊕ I))).mul_const (B^2)

end
end ETCore.Sampling
