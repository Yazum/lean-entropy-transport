import Papers.EntropyTransport.Support.PaddedHost
import Papers.EntropyTransport.Support.RationalLaw
import Papers.EntropyTransport.Support.TypeEvents

open scoped Classical Topology
open Filter ETBase

namespace ETCore.Padded
noncomputable section

variable {V T U J : Type} [Fintype V] [Fintype T] [Fintype U] [Fintype J]
variable {G : SimpleGraph V} {K : SimpleGraph T}

theorem root_upper [Nonempty J] (w : J → (G →g K)) (F : SimpleGraph U) :
    homDensity F (host w) ^ (Fintype.card J : ℝ)⁻¹ ≤ homDensity F K := by
  refine (Real.rpow_le_rpow (homDensity_nonneg _ _) (density_upper w F)
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
  exact Real.pow_rpow_inv_natCast (homDensity_nonneg F K) Fintype.card_ne_zero

theorem uniform_lower [Nonempty (G →g K)] [Nonempty J] (w : J → (G →g K))
    (hw : empirical w = Law.uniform (G →g K)) :
    homDensity G K ^ Fintype.card J /
      ((Fintype.card V : ℝ) ^ Fintype.card V *
        ((Fintype.card J : ℝ) + 1) ^ Fintype.card (G →g K)) ≤ homDensity G (host w) := by
  have h := (type_card_bounds w).1.trans (Nat.cast_le.mpr (lower w))
  rw [hw, Law.uniform_entropy, Real.exp_nat_mul,
    Real.exp_log (by exact_mod_cast Fintype.card_pos)] at h
  simp only [homDensity, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
    Nat.cast_mul, Nat.cast_pow, mul_pow, div_pow, homCount_eq_card G K]
  rw [pow_right_comm (Fintype.card T : ℝ)]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h
    (show 0 ≤ (Fintype.card V : ℝ) ^ Fintype.card V *
      ((Fintype.card T : ℝ) ^ Fintype.card J) ^ Fintype.card V by positivity))
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

variable [Nonempty V] [Nonempty T] [Nonempty (G →g K)]

theorem log_root_lower [Nonempty J] (w : J → (G →g K))
    (hw : empirical w = Law.uniform (G →g K)) :
    Real.exp (Real.log (homDensity G K) -
      (Real.log ((Fintype.card V : ℝ) ^ Fintype.card V) / Fintype.card J +
        typeError (Fintype.card (G →g K)) (Fintype.card J))) ≤
      homDensity G (host w) ^ (Fintype.card J : ℝ)⁻¹ := by
  have hg := (homDensity_pos_iff G K).mpr ‹Nonempty (G →g K)›
  have hp : 0 < homDensity G (host w) :=
    (homDensity_pos_iff G _).mpr ⟨(sectionMap w).toHom⟩
  have hn : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have hb := Real.log_le_log (by positivity) (uniform_lower w hw)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow (_ + 1) _] at hb
  rw [Real.rpow_def_of_pos hp, Real.exp_le_exp, ← div_eq_mul_inv, le_div_iff₀ hn]
  unfold typeError
  field_simp
  linarith only [hb]

theorem uniform_limit {A : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
    (w : ∀ n, A n → (G →g K)) (hw : ∀ n, empirical (w n) = Law.uniform (G →g K))
    (hn : Tendsto (fun n => Fintype.card (A n)) atTop atTop) :
    Tendsto (fun n => homDensity G (host (w n)) ^ (Fintype.card (A n) : ℝ)⁻¹)
      atTop (𝓝 (homDensity G K)) := by
  have he := (typeError_tendsto (Fintype.card (G →g K))).comp hn
  have hd : Tendsto (fun n => Real.log ((Fintype.card V : ℝ) ^ Fintype.card V) /
      (Fintype.card (A n) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have hg := (homDensity_pos_iff G K).mpr ‹Nonempty (G →g K)›
  have ht := ((hd.add he).const_sub (Real.log (homDensity G K))).rexp
  rw [add_zero, sub_zero, Real.exp_log hg] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun n => log_root_lower (w n) (hw n)) (fun n => root_upper (w n) G)

end
end ETCore.Padded
