import Papers.EntropyTransport.Support.TypeBounds

open scoped Classical Topology
open Filter

namespace ETCore
noncomputable section
variable {Ω J : Type*} [Fintype Ω] [Fintype J] [Nonempty J]

def acceptedMass (μ : Law Ω) (J : Type*) [Fintype J] [Nonempty J]
    (D : Law Ω → Prop) : ℝ :=
  (μ.iid J).expect (fun w => if D (empirical w) then 1 else 0)

def acceptedCost (μ : Law Ω) (J : Type*) [Fintype J] [Nonempty J]
    (D : Law Ω → Prop) : ℝ :=
  sInf {r | ∃ w : J → Ω, D (empirical w) ∧ (empirical w).kl μ = r}

theorem acceptedCost_attained (μ : Law Ω) {D : Law Ω → Prop}
    (h : ∃ w : J → Ω, D (empirical w)) :
    ∃ w : J → Ω, D (empirical w) ∧ (empirical w).kl μ = acceptedCost μ J D ∧
      ∀ v : J → Ω, D (empirical v) → (empirical w).kl μ ≤ (empirical v).kl μ := by
  let S := Finset.univ.filter (fun w : J → Ω => D (empirical w))
  have hs : S.Nonempty := by simpa [S, Finset.Nonempty] using h
  obtain ⟨w, hw, hm⟩ := S.exists_min_image (fun w => (empirical w).kl μ) hs
  have hw' := (Finset.mem_filter.mp hw).2
  have hb (v : J → Ω) (hv : D (empirical v)) :=
    hm v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
  refine ⟨w, hw', ?_, hb⟩
  apply Eq.symm
  apply IsLeast.csInf_eq
  refine ⟨⟨w, hw', rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact hb v hv

theorem acceptedMass_by_code (μ : Law Ω) (J : Type*) [Fintype J] [Nonempty J]
    (D : Law Ω → Prop) :
    acceptedMass μ J D =
      ∑ c : CountCode J Ω, if ∃ w : J → Ω, code w = c ∧ D (empirical w)
        then (μ.typeLaw J).val c else 0 := by
  let S := fun c : CountCode J Ω => ∃ w : J → Ω, code w = c ∧ D (empirical w)
  have he (w : J → Ω) : S (code w) ↔ D (empirical w) := by
    constructor
    · rintro ⟨v, hv, hd⟩
      rwa [← (empirical_eq_iff v w).mpr hv]
    · exact fun hw => ⟨w, rfl, hw⟩
  have hh := (μ.iid J).expect_push code (fun c => if S c then 1 else 0)
  simp only [Law.expect, ETBase.finiteExpectation,
    Function.comp_apply, he, mul_ite, mul_one, mul_zero] at hh
  unfold acceptedMass Law.expect ETBase.finiteExpectation
  simp only [mul_ite, mul_one, mul_zero]
  exact hh.symm

theorem acceptedMass_bounds {μ : Law Ω} (hμ : μ.Positive) {D : Law Ω → Prop}
    (h : ∃ w : J → Ω, D (empirical w)) :
    let b := ((Fintype.card J : ℝ) + 1) ^ Fintype.card Ω
    let t := Real.exp (-(Fintype.card J : ℝ) * acceptedCost μ J D)
    t / b ≤ acceptedMass μ J D ∧ acceptedMass μ J D ≤ b * t := by
  intro b t
  obtain ⟨w, hw, he, hm⟩ := acceptedCost_attained μ h
  let S := fun c : CountCode J Ω => ∃ v : J → Ω, code v = c ∧ D (empirical v)
  let f := fun c : CountCode J Ω => if S c then (μ.typeLaw J).val c else 0
  rw [acceptedMass_by_code]
  change t / b ≤ ∑ c, f c ∧ ∑ c, f c ≤ b * t
  constructor
  · have hp (c) : 0 ≤ f c := by
      unfold f
      split_ifs
      · exact (μ.typeLaw J).nonneg _
      · exact le_rfl
    apply le_trans _ (Finset.single_le_sum (fun c _ => hp c) (Finset.mem_univ (code w)))
    rw [show f (code w) = (μ.typeLaw J).val (code w) from if_pos ⟨w, rfl, hw⟩]
    unfold t
    rw [← he]
    exact (type_probability_bounds w (hμ.supports _)).1
  · have hb (c) : f c ≤ t := by
      unfold f
      split_ifs with hc
      · obtain ⟨v, rfl, hv⟩ := hc
        refine (type_probability_bounds v (hμ.supports _)).2.trans ?_
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonpos_left (he.symm.le.trans (hm v hv)) (by simp)
      · exact (Real.exp_pos _).le
    refine (Finset.sum_le_sum (s := Finset.univ) (fun c _ => hb c)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, code_card]
    simp [b]

def typeError (d n : ℕ) : ℝ := d * Real.log ((n : ℝ) + 1) / n

theorem typeError_tendsto (d : ℕ) : Tendsto (typeError d) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_neg_cancel_right] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ)))
  unfold typeError
  simpa only [mul_div_assoc, mul_zero] using h.const_mul (d : ℝ)

theorem acceptedMass_log_bounds {μ : Law Ω} (hμ : μ.Positive) {D : Law Ω → Prop}
    (h : ∃ w : J → Ω, D (empirical w)) :
    let I := acceptedCost μ J D
    let e := typeError (Fintype.card Ω) (Fintype.card J)
    let r := -Real.log (acceptedMass μ J D) / (Fintype.card J : ℝ)
    0 < acceptedMass μ J D ∧ I - e ≤ r ∧ r ≤ I + e := by
  intro I e r
  obtain ⟨hl, hu⟩ := acceptedMass_bounds hμ h
  have hn : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hb : 0 < ((Fintype.card J : ℝ) + 1) ^ Fintype.card Ω := by positivity
  have hz := lt_of_lt_of_le (div_pos (Real.exp_pos _) hb) hl
  have hl' := Real.log_le_log (div_pos (Real.exp_pos _) hb) hl
  have hu' := Real.log_le_log hz hu
  rw [Real.log_div (Real.exp_ne_zero _) hb.ne', Real.log_exp, Real.log_pow] at hl'
  rw [Real.log_mul hb.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_pow] at hu'
  refine ⟨hz, ?_, ?_⟩ <;> unfold r I e typeError <;> field_simp <;> linarith

end
end ETCore
