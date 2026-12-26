import Papers.EntropyTransport.Support.CommonEventEntropy

open scoped BigOperators Classical

namespace ETBase

noncomputable section

variable {Ω Ξ I : Type*} [Fintype Ω] [Fintype Ξ]

theorem finiteKL_eq_neg_entropy_sub {p r : Ω → ℝ}
    (hsupport : ∀ x, r x = 0 → p x = 0) :
    finiteKL p r = -finiteEntropy p - finiteExpectation p (fun x => Real.log (r x)) := by
  simp only [finiteKL, finiteEntropy, finiteExpectation, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib, Real.negMulLog, neg_mul, neg_neg]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hp : p x = 0
  · simp [hp]
  · rw [Real.log_div hp (fun hr => hp (hsupport x hr)), mul_sub]

theorem finiteEntropy_pushforward_eq (w : Ω → ℝ) (X : Ω → Ξ) :
    finiteEntropy (finitePushforward w X) =
      -finiteExpectation w (fun x => Real.log (finitePushforward w X (X x))) := by
  unfold finiteEntropy
  simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  rw [finitePushforward_expectation]
  rfl

variable {α : I → Type*} [∀ i, Fintype (α i)]

end

end ETBase
