import Papers.EntropyTransport.Capacity
import Papers.EntropyTransport.KernelRescale
import Papers.EntropyTransport.Orientation

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore
namespace Collapse
variable {V : Type} [Fintype V] {G : SimpleGraph V} {X : V → Type} [∀ i, Fintype (X i)]
  {A : Factors G X} {μ : ∀ i, Law (X i)}

theorem Zpos (ha : A.Positive) (μ : ∀ i, Law (X i)) (φ : G →g G) : 0 < Z A μ φ :=
  (ha.pull φ).partition _

theorem aligned (hw : WeaklyNorming G) (hc : G.Connected) (e : Edge G) (S : Sides G)
    (hp : A.Plain) (ha : A.Positive)
    (ht : ∀ b, Z A μ (S.flipped b) ≤ Z A μ (S.straight b)) :
    Real.log (A.partition μ) ≤
      (1 / (Fintype.card (Edge G) : ℝ)) * ∑ b, Real.log (Z A μ (S.straight b)) := by
  haveI : Nonempty (Edge G) := ⟨e⟩
  let m : ℝ := Fintype.card (Edge G)
  let t := fun b => Z A μ (S.straight b)
  let c := fun b => Real.exp (-(m⁻¹ * Real.log (t b)))
  have hpos (b : Edge G) : 0 < c b := Real.exp_pos _
  have hm : 0 < m := by unfold m; positivity
  have hcL (b : Edge G) : (c b) ^ Fintype.card (Edge G) * t b = 1 := by
    unfold c
    rw [← Real.exp_nat_mul,show ((Fintype.card (Edge G) : ℝ) * -(m⁻¹ * Real.log (t b))) =
      - Real.log (t b) from by change m * _ = _; field_simp]
    rw [Real.exp_neg, Real.exp_log (Zpos ha μ _),inv_mul_cancel₀ (Zpos ha μ _).ne']
  have hz (φ : G →g G) (h : Good φ) : Z (rescale A c) μ φ ≤ 1 := by
    let b := Edge.image φ e
    have hpt (a : Edge G) : Edge.image φ a = b := h a e
    have hzt : Z A μ φ ≤ t b := by
      rcases S.dichotomy hc b hpt with he|he
      · exact (congrArg (Z A μ) he).le
      · exact (congrArg (Z A μ) he).le.trans (ht b)
    rw [scale_Z,show (∏ a, c (Edge.image φ a)) = c b ^ Fintype.card (Edge G) from by
      simp_rw [hpt,prod_const,card_univ]]
    exact (mul_le_mul_of_nonneg_left hzt (pow_nonneg (hpos b).le _)).trans_eq (hcL b)
  have hcap := capacity hw e (A := rescale A c) hp (scale_pos ha hpos) hz
  rw [scale_partition] at hcap
  have hl := Real.log_le_log (mul_pos (prod_pos (fun b _ => hpos b)) (ha.partition μ)) hcap
  rw [Real.log_mul (prod_pos (fun b _ => hpos b)).ne' (ha.partition μ).ne',
    Real.log_prod (fun b _ => (hpos b).ne'),Real.log_one] at hl
  simp only [c,Real.log_exp,sum_neg_distrib,← mul_sum,t,m] at hl
  rw [one_div]
  linarith
end Collapse

#print axioms Collapse.aligned
end
end EntropyTransport
