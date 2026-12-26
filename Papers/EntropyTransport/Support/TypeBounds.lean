import Papers.EntropyTransport.Support.TypeMode

open scoped Classical
open ETBase

namespace ETCore
noncomputable section

variable {J Ω : Type*} [Fintype J] [Nonempty J] [Fintype Ω]

theorem empirical_pos (w : J → Ω) (j : J) : 0 < (empirical w).val (w j) := by
  have hn : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : 0 < wordCount w (w j) := Fintype.card_pos_iff.mpr ⟨⟨j, rfl⟩⟩
  exact div_pos (by exact_mod_cast hc) hn

theorem empirical_expect (w : J → Ω) (f : Ω → ℝ) :
    (Fintype.card J : ℝ) * (empirical w).expect f = ∑ j, f (w j) := by
  have hn : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change _ * (∑ a, empiricalWeight w a * f a) = _
  rw [← finitePushforward_uniformWordWeight, finitePushforward_expectation, ← Finset.mul_sum,
    mul_inv_cancel_left₀ hn]

theorem iid_word_exp {μ : Law Ω} (w : J → Ω) (h : (empirical w).Supported μ) :
    (μ.iid J).val w = Real.exp (-(Fintype.card J : ℝ) * (empirical w).entropy -
      (Fintype.card J : ℝ) * (empirical w).kl μ) := by
  have hn (j : J) : μ.val (w j) ≠ 0 := fun he => (empirical_pos w j).ne' (h _ he)
  have hp : 0 < ∏ j, μ.val (w j) :=
    Finset.prod_pos fun j _ => (μ.nonneg _).lt_of_ne (Ne.symm (hn j))
  change (∏ j, μ.val (w j)) = _
  apply (Real.log_injOn_pos hp (Real.exp_pos _))
  rw [Real.log_prod (fun j _ => hn j), Real.log_exp, Law.kl_eq h,
    ← empirical_expect w (fun a => Real.log (μ.val a))]
  ring

theorem type_mass_exp {μ : Law Ω} (w : J → Ω) (h : (empirical w).Supported μ) :
    (μ.typeLaw J).val (code w) =
      ((empirical w).typeLaw J).val (code w) *
        Real.exp (-(Fintype.card J : ℝ) * (empirical w).kl μ) := by
  have hs : (empirical w).Supported (empirical w) := fun _ => id
  rw [Law.typeLaw_apply, Law.typeLaw_apply, iid_word_exp w h, iid_word_exp w hs,
    Law.kl_self, mul_zero, sub_zero, mul_assoc, ← Real.exp_add, sub_eq_add_neg]
  simp only [neg_mul]

theorem type_probability_bounds {μ : Law Ω} (w : J → Ω) (h : (empirical w).Supported μ) :
    Real.exp (-(Fintype.card J : ℝ) * (empirical w).kl μ) /
        ((Fintype.card J : ℝ) + 1) ^ Fintype.card Ω ≤ (μ.typeLaw J).val (code w) ∧
    (μ.typeLaw J).val (code w) ≤ Real.exp (-(Fintype.card J : ℝ) * (empirical w).kl μ) := by
  obtain ⟨hl, hu⟩ := empirical_mass_bounds w
  rw [type_mass_exp w h]
  constructor
  · rw [div_le_iff₀ (by positivity), mul_comm _ (((Fintype.card J : ℝ) + 1) ^ Fintype.card Ω),
      ← mul_assoc]
    exact le_mul_of_one_le_left (Real.exp_pos _).le hl
  · exact mul_le_of_le_one_left (Real.exp_pos _).le hu

theorem type_card_bounds (w : J → Ω) :
    Real.exp ((Fintype.card J : ℝ) * (empirical w).entropy) /
        ((Fintype.card J : ℝ) + 1) ^ Fintype.card Ω ≤ Fintype.card (WordTypeClass w) ∧
    (Fintype.card (WordTypeClass w) : ℝ) ≤
        Real.exp ((Fintype.card J : ℝ) * (empirical w).entropy) := by
  have hs : (empirical w).Supported (empirical w) := fun _ => id
  have h := empirical_mass_bounds w
  rw [Law.typeLaw_apply, iid_word_exp w hs, Law.kl_self, mul_zero, sub_zero,
    neg_mul, Real.exp_neg, ← div_eq_mul_inv, ← mul_div_assoc,
    le_div_iff₀ (Real.exp_pos _), div_le_iff₀ (Real.exp_pos _), one_mul] at h
  rw [div_le_iff₀ (by positivity), mul_comm (Fintype.card (WordTypeClass w) : ℝ)]
  exact h

end
end ETCore
