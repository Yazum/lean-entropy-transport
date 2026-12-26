import Papers.EntropyTransport.Support.VertexCorrection

open scoped Classical

namespace ETCore
noncomputable section

variable {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}
variable {X : V → Type} [∀ i, Fintype (X i)] {μ : ∀ i, Law (X i)}
variable {A : Factors G X} {w : Law (F →g G)} {c : ℝ}

def correction (w : Law (F →g G)) (c : ℝ) (α : V → ℝ) : ℝ :=
  ∏ i, α i ^ (vertexLoad w i - c)

def weighted (w : Law U) (z : U → ℝ) : ℝ :=
  ∏ i : w.Atoms, z i.val ^ w.val i.val

theorem weighted_nonneg (p : Law U) {z : U → ℝ} (h : ∀ i, 0 ≤ z i) :
    0 ≤ weighted p z := Finset.prod_nonneg fun i _ => Real.rpow_nonneg (h i.val) _

theorem PartitionTransport.corrected (hw : PartitionTransport w c) (hc : 0 < c)
    (ha : A.Nonnegative) (hb : A.Bounded) (μ : ∀ i, Law (X i)) :
    A.partition μ ^ c * correction w c (A.mass μ) ≤
      weighted w (fun φ => (A.pull φ).partition (fun u => μ (φ u))) := by
  rcases (Factors.partition_nonneg ha μ).eq_or_lt with hz | hp
  · rw [← hz, Real.zero_rpow hc.ne', zero_mul]
    exact weighted_nonneg _ (fun φ => Factors.partition_nonneg (ha.pull φ) _)
  have hm := Factors.mass_pos ha hp
  have hφ := ha.partition_pos_pull hp (F := F)
  have hx := Real.rpow_pos_of_pos hp c
  have hy : 0 < correction w c (A.mass μ) :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hm i) _
  have hz : 0 < weighted w (fun φ => (A.pull φ).partition (fun u => μ (φ u))) :=
    Finset.prod_pos fun φ _ => Real.rpow_pos_of_pos (hφ φ.val) _
  rw [← Real.log_le_log_iff (mul_pos hx hy) hz, Real.log_mul hx.ne' hy.ne', Real.log_rpow hp,
    weighted, w.log_supported_product _ hφ, correction,
    Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (hm i) _).ne')]
  simp_rw [Real.log_rpow (hm _)]
  exact hw.vertex_correction ha hb hp

theorem one_le_correction (hw : Certificate w c) {α : V → ℝ}
    (hp : ∀ i, 0 < α i) (h1 : ∀ i, α i ≤ 1) : 1 ≤ correction w c α := by
  apply Finset.one_le_prod
  intro i _
  simpa only [Real.rpow_zero] using
    (Real.rpow_le_rpow_of_exponent_ge (hp i) (h1 i) (sub_nonpos.mpr (hw.vertex i)))

theorem Certificate.uncorrected (hw : Certificate w c) (hc : 0 < c)
    (hF : ∀ i, ∃ j, F.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j)
    (ha : A.Nonnegative) (hb : A.Bounded) (μ : ∀ i, Law (X i)) :
    A.partition μ ^ c ≤
      weighted w (fun φ => (A.pull φ).partition (fun u => μ (φ u))) := by
  rcases (Factors.partition_nonneg ha μ).eq_or_lt with hz | hp
  · rw [← hz, Real.zero_rpow hc.ne']
    exact weighted_nonneg _ (fun φ => Factors.partition_nonneg (ha.pull φ) _)
  have hw' := (partitionTransport_iff_certificate hF hG).mpr hw
  exact (le_mul_of_one_le_right (Real.rpow_pos_of_pos hp c).le
    (one_le_correction hw (Factors.mass_pos ha hp) (Factors.mass_le_one hb μ))).trans
      (hw'.corrected hc ha hb μ)

end
end ETCore
