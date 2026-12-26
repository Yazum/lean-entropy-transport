import Papers.EntropyTransport.Support.TypeMode
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open scoped Classical Topology
open ETBase Filter

namespace ETCore
noncomputable section

variable {Ω Y : Type*} [Fintype Ω] [Fintype Y]

theorem exists_word_counts {n : ℕ} (k : Ω → ℕ) (hs : ∑ x, k x = n) :
    ∃ w : Fin n → Ω, ∀ x, wordCount w x = k x := by
  let e := Fintype.equivOfCardEq (α := Fin n) (β := Σ x, Fin (k x))
    (by simp [Fintype.card_sigma, hs])
  refine ⟨fun j => (e j).1, fun x => ?_⟩
  let f : {z : Σ a, Fin (k a) // z.1 = x} ≃ Fin (k x) :=
    { toFun := fun z => z.2 ▸ z.1.2
      invFun := fun y => ⟨⟨x, y⟩, rfl⟩
      left_inv := by rintro ⟨⟨b, y⟩, hb⟩; cases hb; rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr ((Equiv.subtypeEquiv e (fun _ => Iff.rfl)).trans f)).trans
    (Fintype.card_fin _)

namespace Law

def l1 (p q : Law Ω) : ℝ := ∑ a, |p.val a - q.val a|

theorem l1_nonneg (p q : Law Ω) : 0 ≤ p.l1 q := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_le_l1 (p q : Law Ω) (a : Ω) : |p.val a - q.val a| ≤ p.l1 q :=
  Finset.single_le_sum (f := fun x => |p.val x - q.val x|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ a)

@[simp] theorem l1_eq_zero {p q : Law Ω} : p.l1 q = 0 ↔ p = q := by
  constructor
  · intro h
    apply Subtype.ext
    funext a
    exact sub_eq_zero.mp (abs_nonpos_iff.mp ((p.abs_le_l1 q a).trans_eq h))
  · rintro rfl
    simp [l1]

theorem continuous_l1 (q : Law Ω) : Continuous (fun p : Law Ω => p.l1 q) := by
  exact continuous_finsetSum _ fun x _ =>
    (((continuous_apply x).comp continuous_subtype_val).sub continuous_const).abs

theorem l1_push (p q : Law Ω) (f : Ω → Y) :
    (p.push f).l1 (q.push f) ≤ p.l1 q := by
  let d := fun x => |p.val x - q.val x|
  have h (y : Y) : |(p.push f).val y - (q.push f).val y| ≤ finitePushforward d f y := by
    simp only [push, finitePushforward, ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro x _
    split_ifs <;> simp [d]
  exact (Finset.sum_le_sum (fun y _ => h y)).trans_eq (sum_finitePushforward d f)

private theorem rounded_counts (p : Law Ω) (n : ℕ) :
    ∃ k : Ω → ℕ, (∑ x, k x) = n ∧
      (∑ x, |(k x : ℝ) - n * p.val x|) ≤ 2 * Fintype.card Ω := by
  obtain ⟨a, _⟩ := p.exists_pos
  let m := fun x => ⌊(n : ℝ) * p.val x⌋₊
  have hm (x) : (m x : ℝ) ≤ n * p.val x :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (p.nonneg x))
  have hs : ∑ x, (n : ℝ) * p.val x = n := by rw [← Finset.mul_sum, p.mass, mul_one]
  have hsum : ∑ x, m x ≤ n := by
    exact_mod_cast (Finset.sum_le_sum (fun x _ => hm x)).trans_eq hs
  let d := n - ∑ x, m x
  have hd : (d : ℝ) = ∑ x, ((n : ℝ) * p.val x - m x) := by
    rw [Finset.sum_sub_distrib, hs, ← Nat.cast_sum, ← Nat.cast_sub hsum]
  have hd' : (d : ℝ) ≤ Fintype.card Ω := by
    rw [hd]
    calc
      _ ≤ ∑ _x : Ω, (1 : ℝ) := Finset.sum_le_sum fun x _ =>
        (sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le)
      _ = _ := by simp
  refine ⟨fun x => m x + if x = a then d else 0, ?_, ?_⟩
  · simp [Finset.sum_add_distrib, d, Nat.add_sub_of_le hsum]
  calc
    _ ≤ ∑ x, (((n : ℝ) * p.val x - m x) + if x = a then (d : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro x _
      rw [Nat.cast_add, add_sub_right_comm]
      apply (abs_add_le _ _).trans
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hm x))]
      split_ifs <;> simp
    _ = (d : ℝ) + d := by rw [Finset.sum_add_distrib, ← hd]; simp
    _ ≤ _ := by linarith

theorem exists_empirical_l1 (p : Law Ω) (n : ℕ) [NeZero n] :
    ∃ w : Fin n → Ω, (empirical w).l1 p ≤ (2 * Fintype.card Ω : ℝ) / n := by
  obtain ⟨k, hs, hk⟩ := p.rounded_counts n
  obtain ⟨w, hw⟩ := exists_word_counts k hs
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨w, (le_div_iff₀ hn).mpr ?_⟩
  unfold l1
  rw [Finset.sum_mul]
  refine le_trans (le_of_eq ?_) hk
  apply Finset.sum_congr rfl
  intro x _
  simp only [empirical, empiricalWeight, Fintype.card_fin, hw]
  rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, sub_mul, div_mul_cancel₀ _ hn.ne', mul_comm]

end Law

def tolerance (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 / 3 : ℝ))

theorem tolerance_tendsto : Tendsto tolerance atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop

theorem eventually_rounding_le (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, (2 * d : ℝ) / n ≤ tolerance n := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (2 * d : ℝ)), eventually_gt_atTop 0]
    with n hn hn'
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn'
  rw [div_le_iff₀ hp, tolerance, ← Real.rpow_add_one hp.ne',
    show -(1 / 3 : ℝ) + 1 = 2 / 3 by norm_num]
  exact hn

end
end ETCore
