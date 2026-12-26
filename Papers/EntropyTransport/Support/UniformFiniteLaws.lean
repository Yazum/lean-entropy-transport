import Papers.EntropyTransport.Support.CommonEventEntropy

open scoped BigOperators Classical

namespace ETBase

noncomputable section

variable {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]

def uniformFiniteWeight (Ω : Type*) [Fintype Ω] : Ω → ℝ :=
  fun _ => 1 / (Fintype.card Ω : ℝ)

theorem uniformFiniteWeight_pos [Nonempty Ω] (x : Ω) :
    0 < uniformFiniteWeight Ω x := by
  exact one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

@[simp] theorem uniformFiniteWeight_sum [Nonempty Ω] :
    ∑ x, uniformFiniteWeight Ω x = 1 := by
  simp [uniformFiniteWeight, ne_of_gt Fintype.card_pos]

theorem uniformFiniteWeight_entropy [Nonempty Ω] :
    finiteEntropy (uniformFiniteWeight Ω) = Real.log (Fintype.card Ω) := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [finiteEntropy, uniformFiniteWeight, Real.negMulLog, one_div, Real.log_inv, neg_mul_neg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

def finiteFiberCount (X : Ω → Ξ) (y : Ξ) : ℕ := Fintype.card {x // X x = y}

omit [Fintype Ξ] in
theorem finiteFiberCount_eq_sum (X : Ω → Ξ) (y : Ξ) :
    (finiteFiberCount X y : ℝ) = ∑ x : Ω, if X x = y then 1 else 0 := by
  simp only [finiteFiberCount, Fintype.card_subtype, Finset.sum_boole]

omit [Fintype Ξ] in
theorem finitePushforward_uniform (X : Ω → Ξ) (y : Ξ) :
    finitePushforward (uniformFiniteWeight Ω) X y =
      (finiteFiberCount X y : ℝ) / Fintype.card Ω := by
  rw [finiteFiberCount_eq_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp [uniformFiniteWeight]

end

end ETBase
