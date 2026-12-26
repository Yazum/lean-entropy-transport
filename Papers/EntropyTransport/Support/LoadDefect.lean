import Papers.EntropyTransport.Support.Defect

open scoped Classical
open ETBase

namespace ETCore
noncomputable section

variable {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}
variable {X : V → Type} [∀ i, Fintype (X i)] {w : Law (F →g G)} {c : ℝ}
variable {μ : ∀ i, Law (X i)} {A : Factors G X}

namespace Decoration

theorem penalty_zero_iff {D : Decoration w X} (h : ∀ φ, (D φ).Positive)
    (hμ : ∀ i, (μ i).Positive) (R : SourceLaws w X) :
    D.penalty h μ R = 0 ↔ R = D.sourceGibbs h μ := by
  have hs (φ : w.Atoms) : (R φ).Supported (D.sourceGibbs h μ φ) :=
    (Factors.gibbsLaw_positive (h φ) (μ := fun u => μ (φ.val u))
      (fun u => hμ (φ.val u))).supports _
  unfold penalty Law.expect finiteExpectation
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun φ _ =>
    mul_nonneg (w.restrict.nonneg φ) (Law.kl_nonneg (hs φ)))]
  constructor
  · intro h0
    exact funext fun φ => (Law.kl_eq_zero_iff (hs φ)).mp
      ((mul_eq_zero.mp (h0 φ (Finset.mem_univ _))).resolve_left φ.property.ne')
  · rintro rfl φ _
    rw [Law.kl_self, mul_zero]

theorem sum_source_gap {D : Decoration w X} (hF : ∀ i, ∃ j, F.Adj i j)
    (h : ∀ φ, (D φ).Positive) (hμ : ∀ i, (μ i).Positive)
    {p : Joint X} {R : SourceLaws w X} (hR : Minimizes μ p R) :
    w.restrict.expect (fun φ => Real.log (D.sourceZ μ φ)) =
      w.restrict.expect (fun φ => (D φ).logEnergy (p.pull φ.val)) -
      w.restrict.expect (fun φ => ((p.tables G).pull φ.val).cost (fun u => μ (φ.val u))) +
      D.penalty h μ R := by
  simp_rw [source_gap hF h hμ hR]
  rw [Law.expect_add, Law.expect_sub, penalty]

end Decoration

namespace Factors

def shared (A : Factors G X) (w : Law (F →g G)) : Decoration w X :=
  fun φ => A.pull φ.val

def loadSlack (A : Factors G X) (w : Law (F →g G)) (c : ℝ) (p : Joint X) :=
  ∑ b, (edgeLoad w b - c) * A.edgeEnergy p b

theorem plain_energy (ha : A.Positive) (h1 : A.Plain) (p : Joint X) :
    A.logEnergy p = ∑ e, A.edgeEnergy p e := by
  rw [logEnergy, A.energy p (fun x _ => (ha.weight x).ne')]
  have hz (i : V) : A.vertexEnergy p i = 0 := by
    unfold vertexEnergy
    simp_rw [h1 i, Real.log_one, Law.expect_const]
  simp only [hz, Finset.sum_const_zero, zero_add]

theorem shared_energy (ha : A.Positive) (h1 : A.Plain) (p : Joint X) (w : Law (F →g G)) :
    w.restrict.expect (fun φ => (A.shared w φ).logEnergy (p.pull φ.val)) =
      ∑ b, edgeLoad w b * A.edgeEnergy p b := by
  rw [edgeLoad, Law.load_sum, ← Law.restrict_expect w]
  apply w.restrict.expect_congr
  intro φ _
  rw [shared, plain_energy (ha.pull φ.val) (fun u => h1 (φ.val u))]
  exact Finset.sum_congr rfl fun e _ => A.pull_edgeEnergy p φ.val e

theorem shared_gap (hF : ∀ i, ∃ j, F.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j)
    (ha : A.Positive) (h1 : A.Plain) (hμ : ∀ i, (μ i).Positive)
    (c : ℝ) (R : SourceLaws w X) (hr : Decoration.Minimizes μ (A.gibbsLaw ha μ) R) :
    let p := A.gibbsLaw ha μ
    w.expect (A.logGap μ c) =
      (A.shared w).penalty (fun φ => ha.pull φ.val) μ R +
      Decoration.budget w c μ p + A.loadSlack w c p := by
  intro p
  unfold logGap
  rw [Law.expect_sub, Law.expect_const, ← Law.restrict_expect w (fun φ =>
    Real.log ((A.pull φ).partition (fun u => μ (φ u))))]
  have hs := Decoration.sum_source_gap (D := A.shared w) hF (fun φ => ha.pull φ.val) hμ hr
  rw [shared_energy ha h1] at hs
  rw [show w.restrict.expect (fun φ =>
    Real.log ((A.pull φ.val).partition (fun u => μ (φ.val u)))) = _ from hs,
    log_partition_eq ha hG hμ, plain_energy ha h1]
  unfold loadSlack Decoration.budget
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, p]
  ring

theorem balanced_equality (hw : Certificate w c)
    (he : (Fintype.card (Edge F) : ℝ) = c * Fintype.card (Edge G))
    (hF : ∀ i, ∃ j, F.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j)
    (ha : A.Positive) (h1 : A.Plain) (hμ : ∀ i, (μ i).Positive)
    (hz : w.expect (A.logGap μ c) = 0) :
    let p := A.gibbsLaw ha μ
    let Q := (A.shared w).sourceGibbs (fun φ => ha.pull φ.val) μ
    Decoration.Minimizes μ p Q ∧ Decoration.budget w c μ p = 0 ∧
      ∀ (φ : w.Atoms) (u : U), (Q φ).single u = p.single (φ.val u) := by
  intro p Q
  obtain ⟨R, hR⟩ := Decoration.exists_minimizers w p hμ
  have hg := shared_gap hF hG ha h1 hμ c R hR
  have hs : A.loadSlack w c (A.gibbsLaw ha μ) = 0 := by
    simp only [loadSlack, hw.balanced he, sub_self, zero_mul, Finset.sum_const_zero]
  dsimp only at hg
  rw [hz, hs, add_zero] at hg
  have hP := Decoration.penalty_nonneg (D := A.shared w) (fun φ => ha.pull φ.val) hμ R
  have hB := Decoration.budget_nonneg hw.information hμ (A.gibbsLaw ha μ)
  have hz' := (add_eq_zero_iff_of_nonneg hP hB).mp hg.symm
  have hq : R = Q := (Decoration.penalty_zero_iff (D := A.shared w)
    (fun φ => ha.pull φ.val) hμ R).mp hz'.1
  rw [hq] at hR
  refine ⟨hR, hz'.2, ?_⟩
  intro φ u
  have hp : p ∈ (p.tables G).extensions := rfl
  rw [EdgeTables.single_eq (hR φ).1 (EdgeTables.pull_mem hp φ.val) hF u, Law.pull_single]

end Factors
end
end ETCore
