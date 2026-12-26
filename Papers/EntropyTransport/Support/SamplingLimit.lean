import Papers.EntropyTransport.Support.SamplingMoments
import Mathlib.MeasureTheory.Integral.Average

open scoped Classical Topology
open Filter MeasureTheory ETBase

namespace ETCore.Sampling
noncomputable section

variable {K I Ω : Type} [Fintype K] [Fintype I] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] in
theorem average_tendsto {f : (I → Ω) → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (x : ∀ n : ℕ, Fin (n+1) → Ω) (ht : Tendsto (fun n => distinct f (x n) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => average f (x n)) atTop (𝓝 0) := by
  have he : Tendsto (fun n => |distinct f (x n)|) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using ht.sqrt
  have hr := (((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_embeddingFraction I)).mul_const B).add he
  rw [sub_self, zero_mul, zero_add] at hr
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hr
  rw [Real.norm_eq_abs, sub_zero]
  have ha := abs_add_le (average f (x n) - distinct f (x n)) (distinct f (x n))
  rw [sub_add_cancel] at ha
  exact ha.trans (add_le_add (collision_bound hb (x n)) le_rfl)

variable {J : K → Type} [∀ k, Fintype (J k)]

theorem simultaneous_centered (f : ∀ k, (J k → Ω) → ℝ)
    (hf : ∀ k, Integrable (f k) (samples μ (J k)))
    (hb : ∀ k, ∃ B, ∀ y, |f k y| ≤ B)
    (hz : ∀ k, ∫ y, f k y ∂samples μ (J k) = 0) :
    ∃ x : ∀ n : ℕ, Fin (n+1) → Ω,
      ∀ k, Tendsto (fun n => average (f k) (x n)) atTop (𝓝 0) := by
  choose B hB using hb
  let err (n : ℕ) (k : K) (x : Fin (n+1) → Ω) := distinct (f k) x ^ 2
  have hi (n : ℕ) (k : K) : Integrable (err n k) (samples μ (Fin (n+1))) :=
    square_integrable (hf k) (hB k)
  choose x hx using fun n : ℕ =>
    exists_le_integral (integrable_finsetSum Finset.univ (fun k _ => hi n k))
  refine ⟨x, fun k => average_tendsto (hB k) x ?_⟩
  have ht : Tendsto (fun n => ∑ j, ∫ y, err n j y ∂samples μ (Fin (n+1))) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun j _ => second_tendsto (hf j) (hB j) (hz j))
  refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) ht
  rw [← integral_finsetSum _ (fun j _ => hi n j)]
  exact (Finset.single_le_sum (f := fun j => err n j (x n)) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ k)).trans (hx n)

theorem simultaneous (f : ∀ k, (J k → Ω) → ℝ)
    (hf : ∀ k, Integrable (f k) (samples μ (J k)))
    (hb : ∀ k, ∃ B, ∀ y, |f k y| ≤ B) :
    ∃ x : ∀ n : ℕ, Fin (n+1) → Ω,
      ∀ k, Tendsto (fun n => average (f k) (x n)) atTop
        (𝓝 (∫ y, f k y ∂samples μ (J k))) := by
  let m k := ∫ y, f k y ∂samples μ (J k)
  let g := fun k y => f k y - m k
  have hi (k : K) : Integrable (g k) (samples μ (J k)) :=
    (hf k).sub (integrable_const _)
  have hg (k : K) : ∃ B, ∀ y, |g k y| ≤ B := by
    obtain ⟨B, hB⟩ := hb k
    exact ⟨B + |m k|, fun y => (abs_sub _ _).trans (add_le_add (hB y) le_rfl)⟩
  have hz (k : K) : ∫ y, g k y ∂samples μ (J k) = 0 := by
    unfold g
    rw [integral_sub (hf k) (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  obtain ⟨x, hx⟩ := simultaneous_centered g hi hg hz
  refine ⟨x, fun k => ?_⟩
  have ht := (hx k).add_const (m k)
  simpa only [g, centered, sub_add_cancel, zero_add] using ht

end
end ETCore.Sampling
