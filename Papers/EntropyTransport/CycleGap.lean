import Papers.EntropyTransport.ParityReward
import Papers.EntropyTransport.SwitchOptimum
import Papers.EntropyTransport.EntropyVariation

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore ETCore.Forest ETBase
namespace Switch

variable {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}

theorem moves_fair (F : SimpleGraph U) {C : Finset U} (hC : 3 ≤ C.card)
    (t : ℝ) (p : Law (Pattern U))
    (hp : ∀ s, p.val s = (Law.uniform (Pattern U)).val s + t * direction C s) :
    Fair F p := by
  intro i j he
  rw [← two_uniform Bool he.ne]
  apply law_ext
  intro f
  rw [Law.expect_push, Law.expect_push]
  simp only [Law.expect, finiteExpectation, hp,add_mul,mul_assoc,Function.comp_apply,
    sum_add_distrib,← Finset.mul_sum, pair_zero hC i j f,mul_zero,add_zero]

theorem improve (hn : ¬F.IsAcyclic) :
    ∃ q : Law (Pattern U), Fair F q ∧
      score F 1 (Law.uniform (Pattern U)) < score F 1 q := by
  obtain ⟨C,hc,h,he⟩ := shortest_set hn
  have hne : ∑ s, direction C s * reward F s ≠ 0 := by
    simp only [reward, ← mul_assoc, ← sum_mul, gain hc h he,one_mul]
    exact (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  simp only [score,one_mul]
  exact variation (Fair F) (reward F) (direction C) (mass_zero h) hne (moves_fair F h)

/-- The strict Jensen gap at the middle of the three switch objectives. -/
theorem gap (hn : ¬ F.IsAcyclic) (φ : F →g G) :
    optimum φ (B V 1) + optimum φ (B V 1) < optimum φ (B V 0) + optimum φ (B V 2) := by
  obtain ⟨q,hq,he⟩ := score_attained φ 1
  have hne : q ≠ Law.uniform (Pattern U) := by
    intro hu
    obtain ⟨p,hp,hl⟩ := improve hn
    rw [hu,Nat.cast_one] at he
    have hb := score_le φ 1 hp
    rw [Nat.cast_one] at hb
    exact hl.not_ge (hb.trans_eq he.symm)
  have h₀ := score_le φ 0 (uniform_fair F)
  have h₂ := score_le φ 2 hq
  norm_num [score] at he h₀ h₂
  linarith only [h₀,h₂,he,strict_uniform hne]

end Switch

#print axioms Switch.improve
#print axioms Switch.gap
end
end EntropyTransport
