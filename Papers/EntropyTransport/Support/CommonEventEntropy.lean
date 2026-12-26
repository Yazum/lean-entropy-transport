import Papers.EntropyTransport.Support.CommonMomentBounds
import Papers.EntropyTransport.Support.EntropyDefinitions
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open scoped BigOperators Classical

namespace ETBase

noncomputable section

variable {Ω Ξ I : Type*} [Fintype Ω] [Fintype Ξ]

def finiteKL (p r : Ω → ℝ) : ℝ := ∑ x, p x * Real.log (p x / r x)

private theorem klTerm_ge_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsupport : b = 0 → a = 0) : a - b ≤ a * Real.log (a / b) := by
  by_cases hb0 : b = 0
  · simp [hb0, hsupport hb0]
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  calc
    a - b = b * (a / b - 1) := by field_simp
    _ ≤ b * ((a / b) * Real.log (a / b)) :=
      mul_le_mul_of_nonneg_left (Real.self_sub_one_le_mul_log (div_nonneg ha hb)) hb
    _ = a * Real.log (a / b) := by field_simp

theorem finiteKL_nonneg {p r : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (hr : ∀ x, 0 ≤ r x)
    (hpsum : ∑ x, p x = 1) (hrsum : ∑ x, r x = 1)
    (hsupport : ∀ x, r x = 0 → p x = 0) : 0 ≤ finiteKL p r := by
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => klTerm_ge_sub (hp x) (hr x) (hsupport x))
  simpa only [Finset.sum_sub_distrib, hpsum, hrsum, sub_self, finiteKL] using hh

omit [Fintype Ξ] in

theorem finitePushforward_pos_iff {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → Ξ) (y : Ξ) :
    0 < finitePushforward w X y ↔ ∃ x, X x = y ∧ 0 < w x := by
  unfold finitePushforward
  rw [Finset.sum_pos_iff_of_nonneg (fun x _ => by split_ifs <;> simp_all)]
  constructor
  · rintro ⟨x, _, hx⟩
    by_cases hxy : X x = y
    · exact ⟨x, hxy, by simpa only [if_pos hxy] using hx⟩
    · simp only [if_neg hxy, lt_self_iff_false] at hx
  · rintro ⟨x, hxy, hx⟩
    exact ⟨x, Finset.mem_univ _, by simpa only [if_pos hxy] using hx⟩

variable {α : I → Type*} [∀ i, Fintype (α i)]

end

end ETBase
