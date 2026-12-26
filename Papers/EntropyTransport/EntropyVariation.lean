import Papers.EntropyTransport.Support.PointwiseSufficiency
import Papers.EntropyTransport.Support.Gibbs

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore ETBase Filter
open scoped Topology

namespace Switch
variable {I : Type} [Fintype I] [Nonempty I]

theorem strict_uniform {p : Law I} (h : p ≠ Law.uniform I) :
    p.entropy < (Law.uniform I).entropy := by
  have hp : (Law.uniform I).Positive := uniformFiniteWeight_pos
  have hkl := Law.kl_pos (hp.supports p) h
  rw [Law.kl_eq (hp.supports p)] at hkl
  change 0 < -p.entropy - p.expect (fun _ => Real.log (1 / (Fintype.card I : ℝ))) at hkl
  rw [Law.expect_const,one_div,Real.log_inv] at hkl
  rw [Law.uniform_entropy]
  linarith

/-- At the uniform law a mass-preserving perturbation has zero first
entropy variation. A nonzero linear variation therefore rules out optimality. -/
theorem variation (L : Law I → Prop) (f a : I → ℝ)
    (ha : ∑ i, a i = 0) (hne : ∑ i, a i * f i ≠ 0)
    (hL : ∀ (t : ℝ) (p : Law I),
      (∀ i, p.val i = (Law.uniform I).val i + t * a i) → L p) :
    ∃ p : Law I, L p ∧ (Law.uniform I).entropy + (Law.uniform I).expect f <
        p.entropy + p.expect f := by
  let u := Law.uniform I
  let w := fun t : ℝ => fun i => u.val i + t * a i
  let H := fun t : ℝ => finiteEntropy (w t)
  have hw0 : w 0 = u.val := by funext i; simp [w]
  have hm (t : ℝ) : ∑ i, w t i = 1 := by
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, ha, u.mass, mul_zero, add_zero]
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 < w t i := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous (fun t => w t i) := by unfold w; fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by change 0 < w 0 i; rw [hw0]; exact uniformFiniteWeight_pos i))
  have hd : DifferentiableAt ℝ H 0 := by
    unfold H finiteEntropy
    apply DifferentiableAt.fun_sum
    intro i _
    exact (Real.differentiableAt_negMulLog (x := w 0 i)
      (by rw [hw0]; exact (uniformFiniteWeight_pos i).ne')).comp 0
        (show DifferentiableAt ℝ (fun t => w t i) 0 by unfold w; fun_prop)
  have hmax : IsLocalMax H 0 := by
    filter_upwards [he] with t ht
    let p : Law I := ⟨w t, fun i => (ht i).le,hm t⟩
    change p.entropy ≤ finiteEntropy (w 0)
    rw [hw0]
    exact p.entropy_le_log_card.trans_eq Law.uniform_entropy.symm
  have hz := hmax.hasDerivAt_eq_zero hd.hasDerivAt
  let b := ∑ i, a i * f i
  by_contra! hall
  have hbad : IsLocalMax (fun t => H t + t * b) 0 := by
    filter_upwards [he] with t ht
    let p : Law I := ⟨w t,fun i => (ht i).le,hm t⟩
    have hp := hall p (hL t p (fun _ => rfl))
    have hx : p.expect f = u.expect f + t * b := by
      change ∑ i, (u.val i + t * a i) * f i = (∑ i, u.val i * f i) + t * b
      simp only [b,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
    rw [hx] at hp
    change p.entropy + t * b ≤ finiteEntropy (w 0) + 0 * b
    rw [hw0, zero_mul, add_zero]
    change _ ≤ u.entropy
    change p.entropy + _ ≤ u.entropy + u.expect f at hp
    linarith
  have h := hbad.hasDerivAt_eq_zero (hd.hasDerivAt.add ((hasDerivAt_id' (0 : ℝ)).mul_const b))
  rw [hz, zero_add, one_mul] at h
  exact hne h
end Switch

#print axioms Switch.strict_uniform
#print axioms Switch.variation
end
end EntropyTransport
