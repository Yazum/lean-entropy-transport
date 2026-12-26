import Papers.EntropyTransport.Support.GeometricWeight

open scoped Classical
open ETBase

namespace ETCore
noncomputable section

variable {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}
variable {X : V → Type} [∀ i, Fintype (X i)] {μ : ∀ i, Law (X i)}
variable {A : Factors G X} {w : Law (F →g G)} {c : ℝ}

namespace Factors

def bare (A : Factors G X) : Factors G X where
  vertex _ _ := 1
  kernel := A.kernel
  transpose := A.transpose

omit [Fintype V] [∀ i, Fintype (X i)] in
theorem bare_nonneg (ha : A.Nonnegative) : A.bare.Nonnegative :=
  ⟨fun _ _ => zero_le_one, ha.2⟩

def mass (A : Factors G X) (μ : ∀ i, Law (X i)) (i : V) := (μ i).expect (A.vertex i)

def tilted (A : Factors G X) (μ : ∀ i, Law (X i)) (ha : A.Nonnegative)
    (hm : ∀ i, 0 < A.mass μ i) (i : V) : Law (X i) :=
  (μ i).gibbs (A.vertex i) (ha.1 i) (hm i)

omit [Fintype V] in
theorem mass_le_one (hb : A.Bounded) (μ : ∀ i, Law (X i)) (i : V) :
    A.mass μ i ≤ 1 :=
  ((μ i).expect_mono (hb.1 i)).trans_eq ((μ i).expect_const _)

theorem partition_nonneg (ha : A.Nonnegative) (μ : ∀ i, Law (X i)) :
    0 ≤ A.partition μ :=
  Finset.sum_nonneg fun x _ => mul_nonneg ((Law.independent μ).nonneg x) (ha.weight x)

theorem mass_pos (ha : A.Nonnegative) (hp : 0 < A.partition μ) (i : V) :
    0 < A.mass μ i := by
  obtain ⟨x, hx, hx'⟩ := ha.partition_pos_iff.mp hp
  have hv := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hx').1 i (Finset.mem_univ i)
  exact (Finset.sum_pos_iff_of_nonneg (f := fun a => (μ i).val a * A.vertex i a)
    (fun a _ => mul_nonneg ((μ i).nonneg a) (ha.1 i a))).mpr
    ⟨x i, Finset.mem_univ _, mul_pos (((μ i).nonneg _).lt_of_ne (hx i).symm)
      ((ha.1 i _).lt_of_ne hv.symm)⟩

theorem split_partition (ha : A.Nonnegative) (hm : ∀ i, 0 < A.mass μ i) :
    A.partition μ = (∏ i, A.mass μ i) * A.bare.partition (A.tilted μ ha hm) := by
  have ht (x : ∀ i, X i) :
      (∏ i, A.mass μ i) * (Law.independent (A.tilted μ ha hm)).val x =
        (Law.independent μ).val x * ∏ i, A.vertex i (x i) := by
    simp only [Law.independent_apply, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    exact mul_div_cancel₀ _ (hm i).ne'
  unfold partition Law.expect finiteExpectation
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, ht, weight, weight, show (∏ i, A.bare.vertex i (x i)) = 1 from
    Finset.prod_eq_one (fun _ _ => rfl), one_mul, mul_assoc]
  rfl

theorem bare_pos (ha : A.Nonnegative) (hm : ∀ i, 0 < A.mass μ i)
    (hp : 0 < A.partition μ) : 0 < A.bare.partition (A.tilted μ ha hm) := by
  rw [split_partition ha hm] at hp
  exact pos_of_mul_pos_right hp (Finset.prod_pos (fun i _ => hm i)).le

theorem log_split (ha : A.Nonnegative) (hm : ∀ i, 0 < A.mass μ i)
    (hp : 0 < A.partition μ) :
    Real.log (A.partition μ) =
      (∑ i, Real.log (A.mass μ i)) + Real.log (A.bare.partition (A.tilted μ ha hm)) := by
  rw [split_partition ha hm, Real.log_mul (Finset.prod_pos (fun i _ => hm i)).ne'
    (bare_pos ha hm hp).ne', Real.log_prod (fun i _ => (hm i).ne')]

end Factors

theorem PartitionTransport.vertex_correction (hw : PartitionTransport w c)
    (ha : A.Nonnegative) (hb : A.Bounded) (hp : 0 < A.partition μ) :
    c * Real.log (A.partition μ) +
      (∑ i, (vertexLoad w i - c) * Real.log (A.mass μ i)) ≤
      w.expect (fun φ => Real.log ((A.pull φ).partition (fun u => μ (φ u)))) := by
  have hm := Factors.mass_pos ha hp
  let ν := A.tilted μ ha hm
  have ht := hw.nonnegative ν (A := A.bare) (fun _ _ => rfl) (Factors.bare_nonneg ha)
    ⟨fun _ _ => le_rfl, hb.2⟩ (Factors.bare_pos ha hm hp)
  have hs (φ : F →g G) :
      Real.log ((A.pull φ).partition (fun u => μ (φ u))) =
        (∑ u, Real.log (A.mass μ (φ u))) +
        Real.log ((A.bare.pull φ).partition (fun u => ν (φ u))) :=
    Factors.log_split (ha.pull φ) (μ := fun u => μ (φ u))
      (fun u => hm (φ u)) (ha.partition_pos_pull hp φ)
  simp_rw [hs]
  rw [Law.expect_add, ← w.load_sum (fun (φ : F →g G) u => φ u) (fun i => Real.log (A.mass μ i)),
    Factors.log_split ha hm hp, mul_add]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, vertexLoad]
  linarith only [ht]

theorem Law.log_supported_product (p : Law U) (f : U → ℝ) (h : ∀ i, 0 < f i) :
    Real.log (∏ a : p.Atoms, f a.val ^ p.val a.val) = p.expect (fun i => Real.log (f i)) := by
  have h1 := p.log_geometric one_ne_zero (fun a => f a.val) (fun a => h a.val)
  rw [← p.restrict_expect]
  simpa only [div_one, one_mul] using h1

end
end ETCore
