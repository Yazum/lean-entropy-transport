import Papers.EntropyTransport.Support.Tensor
import Papers.EntropyTransport.Support.RationalLaw

open scoped Classical Topology
open Filter ETBase

namespace ETCore
noncomputable section

theorem recover_rate {x y a b : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (ha : 0 < a)
    (h : ∀ n : ℕ, a * x ^ n ≤ b * y ^ n) : x ≤ y := by
  by_contra! hn
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hy hx.le)
    (by rwa [div_lt_one hx] : y / x < 1)).const_mul b
  rw [mul_zero] at ht
  apply ha.not_ge
  apply ge_of_tendsto' ht
  intro n
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hx _)]
  exact h n

variable {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}
variable {X : V → Type} [∀ i, Fintype (X i)] {c : ℝ}

def Factors.logGap (A : Factors G X) (μ : ∀ i, Law (X i)) (c : ℝ) (φ : F →g G) : ℝ :=
  Real.log ((A.pull φ).partition (fun u => μ (φ u))) - c * Real.log (A.partition μ)

theorem Compares.block_compare (h : Compares F G c)
    (μ : ∀ i, Law (X i)) {A : Factors G X} (ha : A.Test) (p : Law V)
    (J : Type) [Fintype J] :
    (∑ ψ : G →g G, (∏ i, p.val (ψ i)) *
      (A.pull ψ).partition (fun i => μ (ψ i)) ^ Fintype.card J) ^ c ≤
    ∑ φ : F →g G, (∏ u, p.val (φ u)) *
      (A.pull φ).partition (fun u => μ (φ u)) ^ Fintype.card J := by
  rw [← A.block_power ha p μ G J, ← A.block_power ha p μ F J]
  exact h.weighted _ _ (ha.power J).block_nonneg (ha.power J).block_le_one

theorem Factors.block_lower {A : Factors G X} (ha : A.Positive)
    (p : Law V) (μ : ∀ i, Law (X i)) (n : ℕ) :
    (∏ i, p.val i) * A.partition μ ^ n ≤
      ∑ ψ : G →g G, (∏ i, p.val (ψ i)) *
        (A.pull ψ).partition (fun i => μ (ψ i)) ^ n := by
  let f (ψ : G →g G) :=
    (∏ i, p.val (ψ i)) * (A.pull ψ).partition (fun i => μ (ψ i)) ^ n
  have hf (ψ : G →g G) (_ : ψ ∈ Finset.univ) : 0 ≤ f ψ :=
    mul_nonneg (Finset.prod_nonneg fun i _ => p.nonneg (ψ i))
      (pow_nonneg ((ha.pull ψ).partition (fun i => μ (ψ i))).le n)
  exact Finset.single_le_sum hf (Finset.mem_univ (SimpleGraph.Hom.id : G →g G))

theorem Compares.partition_max [Nonempty V] (h : Compares F G c) (hc : 0 ≤ c)
    (μ : ∀ i, Law (X i)) {A : Factors G X} (ha : A.Test) :
    ∃ φ : F →g G, 0 ≤ A.logGap μ c φ := by
  letI := h.nonempty
  let p := Law.uniform V
  have hp : p.Positive := fun i => uniformFiniteWeight_pos i
  let z (φ : F →g G) := (A.pull φ).partition (fun u => μ (φ u))
  have hz (φ : F →g G) : 0 < z φ := (ha.pos.pull φ).partition _
  let q (φ : F →g G) := ∏ u, p.val (φ u)
  have hq (φ : F →g G) : 0 < q φ := Finset.prod_pos fun _ _ => hp _
  obtain ⟨φ, _, hm⟩ := Finset.univ.exists_max_image z Finset.univ_nonempty
  have hμ := ha.pos.partition μ
  refine ⟨φ, sub_nonneg.mpr ?_⟩
  rw [← Real.log_rpow hμ]
  apply Real.log_le_log (Real.rpow_pos_of_pos hμ c)
  apply recover_rate (Real.rpow_pos_of_pos hμ c) (hz φ).le
    (b := ∑ ψ, q ψ) (Real.rpow_pos_of_pos (Finset.prod_pos
      (s := Finset.univ) (f := p.val) (fun _ _ => hp _)) c)
  intro n
  have hi := h.block_compare μ ha p (Fin n)
  rw [Fintype.card_fin] at hi
  refine le_trans ?_ (hi.trans ?_)
  · rw [← Real.rpow_mul_natCast hμ.le, mul_comm c, Real.rpow_natCast_mul hμ.le,
      ← Real.mul_rpow (Finset.prod_nonneg fun i _ => p.nonneg i) (pow_nonneg hμ.le _)]
    exact Real.rpow_le_rpow (mul_nonneg (Finset.prod_nonneg fun i _ => p.nonneg i)
      (pow_nonneg hμ.le _)) (Factors.block_lower ha.pos p μ n) hc
  · rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun ψ hψ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hz ψ).le (hm ψ hψ) n) (hq ψ).le

end
end ETCore
