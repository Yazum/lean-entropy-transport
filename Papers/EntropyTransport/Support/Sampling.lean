import Papers.EntropyTransport.Support.InjectiveHomDensity
import Papers.EntropyTransport.Support.ProductSamplingDisjoint
import Papers.EntropyTransport.Support.RationalLaw

open scoped Classical Topology
open Filter MeasureTheory ETBase

namespace ETCore.Sampling
noncomputable section

variable {I J Ω : Type} [Fintype I] [Fintype J]

def average (f : (I → Ω) → ℝ) (x : J → Ω) : ℝ :=
  (∑ a : I → J, f (x ∘ a)) / (Fintype.card J : ℝ) ^ Fintype.card I

def distinct (f : (I → Ω) → ℝ) (x : J → Ω) : ℝ :=
  (∑ a : I ↪ J, f (x ∘ a)) / (Fintype.card J : ℝ) ^ Fintype.card I

theorem centered [Nonempty J] (f : (I → Ω) → ℝ) (a : ℝ) (x : J → Ω) :
    average (fun y => f y - a) x = average f x - a := by
  have h : 0 < (Fintype.card J : ℝ) ^ Fintype.card I :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  rw [average, average, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_fun, Nat.cast_pow, sub_div, mul_comm _ a,
    mul_div_cancel_right₀ _ h.ne']

theorem collision_bound [Nonempty J] {f : (I → Ω) → ℝ} {B : ℝ}
    (hb : ∀ y, |f y| ≤ B) (x : J → Ω) :
    |average f x - distinct f x| ≤ (1 - embeddingFraction I J) * B := by
  let bad := {a : I → J // ¬Function.Injective a}
  have he := (embeddingsEquivInjective (U := I) (V := J)).sum_comp
    (fun a => f (x ∘ a.val))
  have hs := Fintype.sum_subtype_add_sum_subtype (fun a : I → J => Function.Injective a)
    (fun a => f (x ∘ a))
  rw [← he] at hs
  have hc : (Fintype.card bad : ℝ) =
      (Fintype.card J : ℝ) ^ Fintype.card I - Fintype.card (I ↪ J) := by
    have ha := Fintype.sum_subtype_add_sum_subtype (fun a : I → J => Function.Injective a)
      (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_fun, Nat.cast_pow] at ha
    rw [← Fintype.card_congr (embeddingsEquivInjective (U := I) (V := J))] at ha
    exact eq_sub_of_add_eq' ha
  have h : 0 < (Fintype.card J : ℝ) ^ Fintype.card I :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have ht : |∑ a : bad, f (x ∘ a.val)| ≤ Fintype.card bad * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun (a : bad) _ => hb (x ∘ a.val)))
  change (∑ a : I ↪ J, f (x ∘ a)) + (∑ a : bad, f (x ∘ a.val)) = _ at hs
  rw [average, distinct, ← sub_div, ← hs, add_sub_cancel_left, abs_div, abs_of_pos h]
  refine (div_le_div_of_nonneg_right ht h.le).trans_eq ?_
  rw [hc, mul_div_right_comm, sub_div, div_self h.ne']
  rfl

end
end ETCore.Sampling
