import Papers.EntropyTransport.Support.ConditionalEntropy
import Papers.EntropyTransport.Support.UniformFiniteLaws

open scoped BigOperators Classical

namespace ETBase

noncomputable section

variable {Ω Ξ Z T : Type*} [Fintype Ω] [Fintype Ξ] [Fintype Z] [Fintype T]

omit [Fintype Ξ] [Fintype Z] in
theorem finitePushforward_pair_support {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → Ξ) (Y : Ω → Z) (z : Ξ × Z) :
    finitePushforward w X z.1 * finitePushforward w Y z.2 = 0 →
      finitePushforward w (fun x => (X x, Y x)) z = 0 := by
  intro hz
  by_contra hxy
  have hpos := lt_of_le_of_ne (finitePushforward_nonneg hw (fun x => (X x, Y x)) z) (Ne.symm hxy)
  obtain ⟨x, hxz, hx⟩ := (finitePushforward_pos_iff hw (fun x => (X x, Y x)) z).mp hpos
  have hX : 0 < finitePushforward w X z.1 := by
    rw [← congrArg Prod.fst hxz]
    exact hx.trans_le (le_finitePushforward hw X x)
  have hY : 0 < finitePushforward w Y z.2 := by
    rw [← congrArg Prod.snd hxz]
    exact hx.trans_le (le_finitePushforward hw Y x)
  exact (mul_pos hX hY).ne' hz

theorem finiteKL_pair_marginals {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → Ξ) (Y : Ω → Z) :
    finiteKL (finitePushforward w (fun x => (X x, Y x)))
        (fun z => finitePushforward w X z.1 * finitePushforward w Y z.2) =
      finiteEntropy (finitePushforward w X) + finiteEntropy (finitePushforward w Y) -
        finiteEntropy (finitePushforward w (fun x => (X x, Y x))) := by
  rw [finiteKL_eq_neg_entropy_sub (finitePushforward_pair_support hw X Y)]
  have hcross : finiteExpectation (finitePushforward w (fun x => (X x, Y x)))
      (fun z => Real.log (finitePushforward w X z.1 * finitePushforward w Y z.2)) =
      -finiteEntropy (finitePushforward w X) - finiteEntropy (finitePushforward w Y) := by
    unfold finiteExpectation
    rw [finitePushforward_expectation]
    have heq : (∑ x, w x * Real.log (finitePushforward w X (X x) * finitePushforward w Y (Y x))) =
        finiteExpectation w (fun x => Real.log (finitePushforward w X (X x))) +
          finiteExpectation w (fun x => Real.log (finitePushforward w Y (Y x))) := by
      simp only [finiteExpectation, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : w x = 0
      · simp [hx]
      have hp : 0 < w x := lt_of_le_of_ne (hw x) (Ne.symm hx)
      rw [Real.log_mul (hp.trans_le (le_finitePushforward hw X x)).ne'
        (hp.trans_le (le_finitePushforward hw Y x)).ne', mul_add]
    rw [heq, finiteEntropy_pushforward_eq, finiteEntropy_pushforward_eq]
    ring
  rw [hcross]
  ring

theorem finiteEntropy_pair_le_sum {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hwsum : ∑ x, w x = 1) (X : Ω → Ξ) (Y : Ω → Z) :
    finiteEntropy (finitePushforward w (fun x => (X x, Y x))) ≤
      finiteEntropy (finitePushforward w X) + finiteEntropy (finitePushforward w Y) := by
  have hp : ∑ z, finitePushforward w (fun x => (X x, Y x)) z = 1 := by simpa using hwsum
  have hr : ∑ z : Ξ × Z, finitePushforward w X z.1 * finitePushforward w Y z.2 = 1 := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, sum_finitePushforward, hwsum, mul_one]
  have hh := finiteKL_nonneg (finitePushforward_nonneg hw _)
    (fun z => mul_nonneg (finitePushforward_nonneg hw X z.1) (finitePushforward_nonneg hw Y z.2))
    hp hr (finitePushforward_pair_support hw X Y)
  rw [finiteKL_pair_marginals hw X Y] at hh
  linarith

theorem conditionalEntropy_pair_le_sum {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → Ξ) (Y : Ω → Z) (W : Ω → T) :
    conditionalEntropy w (fun x => (X x, Y x)) W ≤
      conditionalEntropy w X W + conditionalEntropy w Y W := by
  unfold conditionalEntropy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : finitePushforward w W z = 0
  · simp [hz]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (finiteEntropy_pair_le_sum (conditionalWeight_nonneg hw W z) (conditionalWeight_sum W z hz) X Y)
    (finitePushforward_nonneg hw W z)

theorem finiteEntropy_le_log_card {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hwsum : ∑ x, w x = 1) : finiteEntropy w ≤ Real.log (Fintype.card Ω) := by
  have hpos : 0 < ∑ x, w x := by rw [hwsum]; norm_num
  obtain ⟨x, _, _⟩ := (Finset.sum_pos_iff_of_nonneg (fun x _ => hw x)).mp hpos
  letI : Nonempty Ω := ⟨x⟩
  have hh := finiteKL_nonneg hw (fun x => (uniformFiniteWeight_pos (Ω := Ω) x).le)
    hwsum (uniformFiniteWeight_sum (Ω := Ω))
    (fun x hx => ((uniformFiniteWeight_pos (Ω := Ω) x).ne' hx).elim)
  rw [finiteKL_eq_neg_entropy_sub
    (fun x hx => ((uniformFiniteWeight_pos (Ω := Ω) x).ne' hx).elim)] at hh
  have hex : finiteExpectation w (fun x => Real.log (uniformFiniteWeight Ω x)) =
      -Real.log (Fintype.card Ω) := by
    simp only [uniformFiniteWeight, one_div, Real.log_inv]
    exact finiteExpectation_const w hwsum _
  rw [hex] at hh
  linarith

end

end ETBase
