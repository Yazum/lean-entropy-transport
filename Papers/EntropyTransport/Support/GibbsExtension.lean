import Papers.EntropyTransport.Support.Factors

open scoped Classical

namespace ETCore.Factors
noncomputable section

variable {I : Type*} [Fintype I] {X : I → Type*} [∀ i, Fintype (X i)]
variable {G : SimpleGraph I} {A : Factors G X} {p q μ : Joint X}

private theorem lift_observation {Y : Type*} [Fintype Y] (f : (∀ i, X i) → Y)
    (h : p.push f = q.push f) {x : ∀ i, X i} (hx : p.val x ≠ 0) :
    ∃ y, f y = f x ∧ 0 < q.val y := by
  apply (q.push_apply_pos_iff f _).mp
  rw [← h]
  exact (p.push_apply_pos_iff f _).mpr ⟨x, rfl, (p.nonneg x).lt_of_ne (Ne.symm hx)⟩

theorem weight_support_of_marginals (hv : p.single = q.single) (he : p.tables G = q.tables G)
    (hq : ∀ y, q.val y ≠ 0 → A.weight y ≠ 0) :
    ∀ x, p.val x ≠ 0 → A.weight x ≠ 0 := by
  intro x hx
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    obtain ⟨y, hy, hpos⟩ := lift_observation (p := p) (q := q) (fun t => t i) (congrFun hv i) hx
    rw [← show y i = x i from hy]
    exact Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (hq y hpos.ne')).1 i (Finset.mem_univ _)
  · apply Finset.prod_ne_zero_iff.mpr
    intro e _
    obtain ⟨y, hy, hpos⟩ := lift_observation (p := p) (q := q) (fun t => (t e.src, t e.dst))
      (congrFun (congrFun (congrFun he e.src) e.dst) e.adj) hx
    have hy' : A.edge e y ≠ 0 :=
      Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (hq y hpos.ne')).2 e (Finset.mem_univ _)
    obtain ⟨hl, hr⟩ := Prod.mk.inj hy
    simpa only [edge, hl, hr] using hy'

variable {ha : A.Nonnegative} {hz : 0 < μ.expect A.weight}

theorem same_marginals_gap (hμ : μ.Positive)
    (hv : p.single = (μ.gibbs A.weight ha.weight hz).single)
    (he : p.tables G = (μ.gibbs A.weight ha.weight hz).tables G) :
    p.Supported (μ.gibbs A.weight ha.weight hz) ∧
    p.kl μ - (μ.gibbs A.weight ha.weight hz).kl μ =
      p.kl (μ.gibbs A.weight ha.weight hz) := by
  let q := μ.gibbs A.weight ha.weight hz
  have hq : ∀ y, q.val y ≠ 0 → A.weight y ≠ 0 :=
    fun y hy e => hy ((Law.gibbs_zero_iff y).mpr (.inr e))
  have hp := weight_support_of_marginals hv he hq
  have hs : p.Supported q := Law.supported_gibbs_iff.mpr
    ⟨hμ.supports p, fun x hx => Classical.byContradiction fun h => hp x h hx⟩
  exact ⟨hs, Law.gibbs_kl_gap hs (energy_eq hp hq hv he)⟩

theorem same_marginals_minimum (hμ : μ.Positive)
    (hv : p.single = (μ.gibbs A.weight ha.weight hz).single)
    (he : p.tables G = (μ.gibbs A.weight ha.weight hz).tables G) :
    (μ.gibbs A.weight ha.weight hz).kl μ ≤ p.kl μ ∧
    (p.kl μ = (μ.gibbs A.weight ha.weight hz).kl μ ↔ p = μ.gibbs A.weight ha.weight hz) := by
  obtain ⟨hs, hg⟩ := same_marginals_gap (ha := ha) hμ hv he
  rw [← sub_nonneg, ← sub_eq_zero, hg, Law.kl_eq_zero_iff hs]
  exact ⟨Law.kl_nonneg hs, Iff.rfl⟩

theorem gibbs_cost (A : Factors G X) (ha : A.Nonnegative) (hG : ∀ i, ∃ j, G.Adj i j)
    {m : ∀ i, Law (X i)} (hm : ∀ i, (m i).Positive) (hZ : 0 < A.partition m) :
    let r := Law.independent m
    let Q := r.gibbs A.weight ha.weight hZ
    Q.kl r = (Q.tables G).cost m := by
  intro r Q
  have hQ : Q ∈ (Q.tables G).extensions := rfl
  have hc : (Q.tables G).Compatible := ⟨Q, hQ⟩
  obtain ⟨p, hp, he, _⟩ := hc.cost_attained hm
  have hv := funext (EdgeTables.single_eq hp hQ hG)
  have hmin := (same_marginals_minimum (A := A) (ha := ha) (hz := hZ)
    (Law.independent_positive hm) hv hp).1
  exact le_antisymm (hmin.trans_eq he) (EdgeTables.cost_le hQ hm)

end
end ETCore.Factors
