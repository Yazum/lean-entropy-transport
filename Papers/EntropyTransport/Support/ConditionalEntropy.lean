import Papers.EntropyTransport.Support.MarginalRelativeEntropy

open scoped BigOperators Classical

namespace ETBase

noncomputable section

variable {Ω Ξ Z : Type*} [Fintype Ω] [Fintype Ξ] [Fintype Z]

def conditionalWeight (w : Ω → ℝ) (Y : Ω → Ξ) (y : Ξ) (x : Ω) : ℝ :=
  (if Y x = y then w x else 0) / finitePushforward w Y y

omit [Fintype Ξ] in
theorem conditionalWeight_nonneg {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (Y : Ω → Ξ) (y : Ξ) (x : Ω) : 0 ≤ conditionalWeight w Y y x := by
  apply div_nonneg _ (finitePushforward_nonneg hw Y y)
  split_ifs <;> simp_all

omit [Fintype Ξ] in
theorem conditionalWeight_sum {w : Ω → ℝ} (Y : Ω → Ξ) (y : Ξ)
    (hy : finitePushforward w Y y ≠ 0) : ∑ x, conditionalWeight w Y y x = 1 := by
  simp only [conditionalWeight, ← Finset.sum_div]
  exact div_self hy

omit [Fintype Ξ] in
theorem weighted_conditionalWeight {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (Y : Ω → Ξ) (y : Ξ) (x : Ω) :
    finitePushforward w Y y * conditionalWeight w Y y x = if Y x = y then w x else 0 := by
  by_cases hy : finitePushforward w Y y = 0
  · have hh : (if Y x = y then w x else 0) = 0 := by
      split_ifs with hxy
      · have hx := le_finitePushforward hw Y x
        rw [hxy, hy] at hx
        exact le_antisymm hx (hw x)
      · rfl
    simp [hy, hh]
  · unfold conditionalWeight
    field_simp

omit [Fintype Ξ] [Fintype Z] in

theorem finitePushforward_joint_eq {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → Z) (Y : Ω → Ξ) (y : Ξ) (z : Z) :
    finitePushforward w (fun x => (X x, Y x)) (z, y) =
      finitePushforward w Y y * finitePushforward (conditionalWeight w Y y) X z := by
  simp only [finitePushforward, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hX : X x = z
  · simp only [hX, if_true]
    simpa only [finitePushforward, Prod.mk.injEq, true_and] using
      (weighted_conditionalWeight hw Y y x).symm
  · simp [hX, Prod.mk.injEq]

omit [Fintype Ξ] in
theorem finitePushforward_injective_apply (w : Ω → ℝ) (X : Ω → Ξ)
    (hX : Function.Injective X) (x : Ω) : finitePushforward w X (X x) = w x := by
  simp [finitePushforward, hX.eq_iff]

theorem finiteEntropy_pushforward_inj (w : Ω → ℝ) (X : Ω → Ξ)
    (hX : Function.Injective X) : finiteEntropy (finitePushforward w X) = finiteEntropy w := by
  rw [finiteEntropy_pushforward_eq]
  simp only [finitePushforward_injective_apply w X hX, finiteExpectation, finiteEntropy,
    Real.negMulLog, neg_mul, Finset.sum_neg_distrib]

def conditionalEntropy (w : Ω → ℝ) (X : Ω → Z) (Y : Ω → Ξ) : ℝ :=
  ∑ y, finitePushforward w Y y * finiteEntropy (finitePushforward (conditionalWeight w Y y) X)

theorem finiteEntropy_pair_chain {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → Z) (Y : Ω → Ξ) :
    finiteEntropy (finitePushforward w (fun x => (X x, Y x))) =
      finiteEntropy (finitePushforward w Y) + conditionalEntropy w X Y := by
  unfold finiteEntropy conditionalEntropy
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [finitePushforward_joint_eq hw X Y, Real.negMulLog_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hnorm (y : Ξ) :
      (∑ z, finitePushforward (conditionalWeight w Y y) X z) *
        Real.negMulLog (finitePushforward w Y y) = Real.negMulLog (finitePushforward w Y y) := by
    rw [sum_finitePushforward]
    by_cases hy : finitePushforward w Y y = 0
    · simp [hy]
    · rw [conditionalWeight_sum Y y hy, one_mul]
  simp only [hnorm]
  rfl

theorem conditionalEntropy_eq_sub {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → Z) (Y : Ω → Ξ) :
    conditionalEntropy w X Y = finiteEntropy (finitePushforward w (fun x => (X x, Y x))) -
      finiteEntropy (finitePushforward w Y) := by rw [finiteEntropy_pair_chain hw X Y]; ring

end

end ETBase
