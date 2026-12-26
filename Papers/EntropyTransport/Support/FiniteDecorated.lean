import Papers.EntropyTransport.Support.Defect

open scoped Classical Topology
open Filter ETBase

namespace ETCore
noncomputable section

variable {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}
variable {X : V → Type} {w : Law (F →g G)} {c : ℝ}

namespace Decoration

variable {D : Decoration w X}

def combined (D : Decoration w X) (c : ℝ) (x : ∀ i, X i) : ℝ :=
  ∏ φ : w.Atoms, (D φ).weight (fun u => x (φ.val u)) ^ (w.val φ.val / c)

def regularize (D : Decoration w X) (t : ℝ) : Decoration w X :=
  fun φ => (D φ).regularize t

theorem weight_le_regularize {I : Type} [Fintype I] {J : SimpleGraph I} {Y : I → Type}
    {A : Factors J Y} (h : A.Nonnegative) (t : ℝ) (y : ∀ i, Y i) :
    A.weight y ≤ (A.regularize t).weight y := by
  have hv : (∏ i, A.vertex i (y i)) ≤ ∏ i, (A.regularize t).vertex i (y i) :=
    Finset.prod_le_prod (fun i _ => h.1 i _) (fun _ _ => le_max_left _ _)
  have he : (∏ e, A.edge e y) ≤ ∏ e, (A.regularize t).edge e y :=
    Finset.prod_le_prod (fun e _ => h.2 _ _ e.adj _ _) (fun _ _ => le_max_left _ _)
  exact mul_le_mul hv he (Finset.prod_nonneg fun e _ => h.2 _ _ e.adj _ _)
    ((Finset.prod_nonneg fun i _ => h.1 i _).trans hv)

variable [∀ i, Fintype (X i)] {μ : ∀ i, Law (X i)}

theorem positive (hw : Certificate w c) (hc : 0 < c)
    (hF : ∀ i, ∃ j, F.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j)
    (h : ∀ φ, (D φ).Positive) (hμ : ∀ i, (μ i).Positive) :
    (Law.independent μ).expect (D.combined c) ^ c ≤
      ∏ φ : w.Atoms, D.sourceZ μ φ ^ w.val φ.val := by
  choose x₀ _ using fun i => (μ i).exists_pos
  let p := (D.target c x₀).gibbsLaw (D.target_positive c x₀ h) μ
  obtain ⟨R, hR⟩ := exists_minimizers w p hμ
  obtain ⟨hg, hk, hb⟩ := defect hw hc hF hG h hμ x₀ R hR
  have hpos := (D.target_positive c x₀ h).partition μ
  have hs (φ : w.Atoms) : 0 < D.sourceZ μ φ := (h φ).partition _
  have he : D.combined c = (D.target c x₀).weight :=
    (funext (D.target_weight c x₀ (fun φ => (h φ).nonnegative))).symm
  rw [he, ← Factors.partition, ← Real.log_le_log_iff (Real.rpow_pos_of_pos hpos c)
    (Finset.prod_pos fun φ _ => Real.rpow_pos_of_pos (hs φ) _), Real.log_rpow hpos]
  have hl := w.log_geometric one_ne_zero (D.sourceZ μ) hs
  simp only [div_one, one_mul] at hl
  rw [hl]
  exact sub_nonneg.mp (show 0 ≤ D.logGap c x₀ μ from hg.symm ▸ add_nonneg hk hb)

theorem nonnegative (hw : Certificate w c) (hc : 0 < c)
    (hF : ∀ i, ∃ j, F.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j)
    (h : ∀ φ, (D φ).Nonnegative) (hμ : ∀ i, (μ i).Positive) :
    (Law.independent μ).expect (D.combined c) ^ c ≤
      ∏ φ : w.Atoms, D.sourceZ μ φ ^ w.val φ.val := by
  have ht (φ : w.Atoms) : Tendsto (fun t => (D.regularize t).sourceZ μ φ ^ w.val φ.val)
      (𝓝[>] 0) (𝓝 (D.sourceZ μ φ ^ w.val φ.val)) :=
    (Factors.regularize_tendsto (h φ) (fun u => μ (φ.val u))).rpow_const (Or.inr φ.property.le)
  apply ge_of_tendsto (tendsto_finsetProd Finset.univ (fun φ _ => ht φ))
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hz : ∀ φ, (D.regularize t φ).Positive := fun φ => (D φ).regularize_pos ht'
  refine le_trans ?_ (positive hw hc hF hG hz hμ)
  have hp (x : ∀ i, X i) : 0 ≤ D.combined c x :=
    Finset.prod_nonneg fun φ _ => Real.rpow_nonneg ((h φ).weight _) _
  have hn := ((Law.independent μ).expect_const 0).symm.le.trans
    ((Law.independent μ).expect_mono hp)
  apply Real.rpow_le_rpow hn _ hc.le
  exact (Law.independent μ).expect_mono fun x =>
    Finset.prod_le_prod (fun φ _ => Real.rpow_nonneg ((h φ).weight _) _)
      (fun φ _ => Real.rpow_le_rpow ((h φ).weight _) (weight_le_regularize (h φ) t _)
        (div_nonneg φ.property.le hc.le))

def restrict (D : Decoration w X) (μ : ∀ i, Law (X i)) :
    Decoration w (fun i => (μ i).Atoms) :=
  fun φ => (D φ).restrict (fun u => μ (φ.val u))

theorem finite_independent (hw : Certificate w c) (hc : 0 < c)
    (hF : ∀ i, ∃ j, F.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j)
    (h : ∀ φ, (D φ).Nonnegative) (μ : ∀ i, Law (X i)) :
    (Law.independent μ).expect (D.combined c) ^ c ≤
      ∏ φ : w.Atoms, D.sourceZ μ φ ^ w.val φ.val := by
  have hr : ∀ φ, (D.restrict μ φ).Nonnegative :=
    fun φ => ⟨fun i a => (h φ).1 i a.val, fun i j e a b => (h φ).2 i j e a.val b.val⟩
  have hi := nonnegative hw hc hF hG hr (μ := fun i => (μ i).restrict)
    (fun i => (μ i).restrict_positive)
  have hs (φ : w.Atoms) :
      (D.restrict μ).sourceZ (fun i => (μ i).restrict) φ = D.sourceZ μ φ :=
    (D φ).restrict_partition (fun u => μ (φ.val u))
  simp_rw [hs] at hi
  have he : (Law.independent (fun i => (μ i).restrict)).expect ((D.restrict μ).combined c) =
      (Law.independent μ).expect (D.combined c) := by
    choose x₀ _ using fun i => (μ i).exists_pos
    have hwgt : (D.target c x₀).weight = D.combined c := funext (D.target_weight c x₀ h)
    rw [← hwgt, ← Factors.partition, ← Factors.restrict_partition _ μ]
    apply Law.expect_congr
    intro x _
    exact (D.target_weight c x₀ h (fun i => (x i).val)).symm
  rwa [he] at hi

end Decoration
end
end ETCore
