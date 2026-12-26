import Papers.EntropyTransport.Support.Law
import Mathlib.Data.ENNReal.BigOperators

open scoped Classical ENNReal
open ETBase

namespace ETCore.Law
noncomputable section

variable {Ω : Type*} [Fintype Ω]

def kl (p q : Law Ω) : ℝ := finiteKL p.val q.val

variable {p q : Law Ω}

theorem kl_nonneg (h : p.Supported q) : 0 ≤ p.kl q :=
  finiteKL_nonneg p.nonneg q.nonneg p.mass q.mass h

@[simp] theorem kl_self (p : Law Ω) : p.kl p = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : p.val x = 0 <;> simp [hx]

private theorem strict_term {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : b = 0 → a = 0) (hne : a ≠ b) : a - b < a * Real.log (a / b) := by
  have hb' : 0 < b := hb.lt_of_ne (fun he => hne ((hs he.symm).trans he))
  have hn : a / b ≠ 1 := fun he => hne ((div_eq_one_iff_eq hb'.ne').mp he)
  calc
    a - b = b * (a / b - 1) := by field_simp
    _ < b * (a / b * Real.log (a / b)) :=
      mul_lt_mul_of_pos_left (Real.self_sub_one_lt_mul_log (div_nonneg ha hb) hn) hb'
    _ = _ := by field_simp

theorem kl_pos (h : p.Supported q) (hne : p ≠ q) : 0 < p.kl q := by
  have hex : ∃ x, p.val x ≠ q.val x := by
    by_contra! he
    exact hne (Subtype.ext (funext he))
  obtain ⟨x, hx⟩ := hex
  calc
    0 = ∑ y, (p.val y - q.val y) := by rw [Finset.sum_sub_distrib, mass, mass, sub_self]
    _ < ∑ y, p.val y * Real.log (p.val y / q.val y) := by
      apply Finset.sum_lt_sum _ ⟨x, Finset.mem_univ _, strict_term (p.nonneg x) (q.nonneg x) (h x) hx⟩
      intro y _
      by_cases he : p.val y = q.val y
      · by_cases h0 : q.val y = 0 <;> simp [he, h0]
      · exact (strict_term (p.nonneg y) (q.nonneg y) (h y) he).le
    _ = _ := rfl

theorem kl_eq_zero_iff (h : p.Supported q) : p.kl q = 0 ↔ p = q := by
  constructor
  · exact fun he => Classical.byContradiction fun hn => (kl_pos h hn).ne' he
  · rintro rfl
    exact kl_self _

theorem kl_eq (h : p.Supported q) :
    p.kl q = -p.entropy - p.expect (fun x => Real.log (q.val x)) :=
  finiteKL_eq_neg_entropy_sub h

theorem continuous_expect (f : Ω → ℝ) : Continuous (fun p : Law Ω => p.expect f) := by
  unfold expect finiteExpectation
  exact continuous_finsetSum _ fun x _ =>
    ((continuous_apply x).comp continuous_subtype_val).mul continuous_const

theorem continuous_kl (hq : q.Positive) : Continuous (fun p : Law Ω => p.kl q) := by
  simp_rw [fun p : Law Ω => kl_eq (hq.supports p)]
  exact continuous_entropy.neg.sub (continuous_expect _)

end
end ETCore.Law
