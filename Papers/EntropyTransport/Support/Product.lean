import Papers.EntropyTransport.Support.Marginals
import Papers.EntropyTransport.Support.Divergence

open scoped Classical ENNReal
open ETBase

namespace ETCore.Law
noncomputable section

variable {I : Type*} [Fintype I] {X : I → Type*} [∀ i, Fintype (X i)]

def independent (μ : ∀ i, Law (X i)) : Joint X :=
  ⟨piWeight (fun i => (μ i).val), fun _ => Finset.prod_nonneg fun i _ => (μ i).nonneg _,
    by rw [sum_piWeight]; simp⟩

theorem independent_apply (μ : ∀ i, Law (X i)) (x : ∀ i, X i) :
    (independent μ).val x = ∏ i, (μ i).val (x i) := rfl

theorem independent_positive {μ : ∀ i, Law (X i)} (hμ : ∀ i, (μ i).Positive) :
    (independent μ).Positive :=
  fun x => Finset.prod_pos fun i _ => hμ i (x i)

theorem expect_independent_prod (μ : ∀ i, Law (X i)) (f : ∀ i, X i → ℝ) :
    (independent μ).expect (fun x => ∏ i, f i (x i)) = ∏ i, (μ i).expect (f i) := by
  unfold expect finiteExpectation
  simp only [independent_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i xi => (μ i).val xi * f i xi)).symm

@[simp] theorem independent_single (μ : ∀ i, Law (X i)) (i : I) :
    (independent μ).single i = μ i := by
  apply Subtype.ext
  funext a
  let f : ∀ j, X j → ℝ := fun j y => if h : j = i then
    (if h ▸ y = a then 1 else 0) else 1
  have hf (x : ∀ j, X j) : (∏ j, f j (x j)) = if x i = a then 1 else 0 := by
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _) (by
      intro j _ hj; simp [f, hj])]
    simp [f]
  have he := expect_independent_prod μ f
  simp_rw [hf] at he
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _) (by
    intro j _ hj; simp [f, hj, expect, finiteExpectation])] at he
  simpa only [single, push, finitePushforward, expect, finiteExpectation, f,
    dif_pos rfl, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq'] using he

theorem supported_independent_iff (p : Joint X) (μ : ∀ i, Law (X i)) :
    p.Supported (independent μ) ↔ ∀ i, (p.single i).Supported (μ i) := by
  constructor
  · intro h i a ha
    by_contra hn
    have hpos := ((p.single i).nonneg a).lt_of_ne (Ne.symm hn)
    obtain ⟨x, hx, hx'⟩ := (p.push_apply_pos_iff (fun x => x i) a).mp hpos
    apply hx'.ne'
    apply h x
    rw [independent_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [show x i = a from hx, ha])
  · intro h x hx
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hx
    apply le_antisymm _ (p.nonneg x)
    exact (le_finitePushforward p.nonneg (fun x => x i) x).trans_eq (h i _ hi)

def totalCorrelation (p : Joint X) : ℝ :=
  (∑ i, (p.single i).entropy) - p.entropy

theorem expect_log_independent {p : Joint X} {μ : ∀ i, Law (X i)}
    (h : p.Supported (independent μ)) :
    p.expect (fun x => Real.log ((independent μ).val x)) =
      ∑ i, (p.single i).expect (fun a => Real.log ((μ i).val a)) := by
  simp only [single, expect_push]
  simp only [expect, finiteExpectation, Function.comp_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : p.val x = 0
  · simp [hx]
  have hm : (∏ i, (μ i).val (x i)) ≠ 0 := fun he => hx (h x he)
  rw [independent_apply, Real.log_prod (Finset.prod_ne_zero_iff.mp hm), Finset.mul_sum]

theorem kl_independent {p : Joint X} {μ : ∀ i, Law (X i)}
    (h : p.Supported (independent μ)) :
    p.kl (independent μ) = p.totalCorrelation + ∑ i, (p.single i).kl (μ i) := by
  have hs := (p.supported_independent_iff μ).mp h
  rw [kl_eq h, expect_log_independent h, totalCorrelation]
  simp_rw [fun i => kl_eq (hs i)]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

end
end ETCore.Law
