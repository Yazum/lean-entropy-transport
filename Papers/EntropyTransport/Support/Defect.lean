import Papers.EntropyTransport.Support.GeometricWeight

open scoped Classical

namespace ETCore
noncomputable section

variable {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}
variable {X : V → Type} [∀ i, Fintype (X i)] {w : Law (F →g G)} {c : ℝ}

abbrev SourceLaws (w : Law (F →g G)) (X : V → Type) [∀ i, Fintype (X i)] :=
  (φ : w.Atoms) → Joint (fun u => X (φ.val u))

namespace Decoration

variable {μ : ∀ i, Law (X i)} {D : Decoration w X}

def Minimizes (μ : ∀ i, Law (X i)) (p : Joint X) (R : SourceLaws w X) : Prop :=
  ∀ φ, R φ ∈ ((p.tables G).pull φ.val).extensions ∧
    (R φ).kl (Law.independent (fun u => μ (φ.val u))) =
      ((p.tables G).pull φ.val).cost (fun u => μ (φ.val u))

theorem exists_minimizers (w : Law (F →g G)) (p : Joint X) (hμ : ∀ i, (μ i).Positive) :
    ∃ R : SourceLaws w X, Minimizes μ p R := by
  have h : (p.tables G).Compatible := ⟨p, rfl⟩
  choose R hR he _ using fun φ : w.Atoms => (h.pull φ.val).cost_attained
    (μ := fun u => μ (φ.val u)) (fun u => hμ (φ.val u))
  exact ⟨R, fun φ => ⟨hR φ, he φ⟩⟩

def budget (w : Law (F →g G)) (c : ℝ) (μ : ∀ i, Law (X i)) (p : Joint X) : ℝ :=
  c * (p.tables G).cost μ -
    w.restrict.expect fun φ => ((p.tables G).pull φ.val).cost (fun u => μ (φ.val u))

theorem budget_nonneg (hw : InformationTransport w c) (hμ : ∀ i, (μ i).Positive)
    (p : Joint X) : 0 ≤ budget w c μ p := by
  rw [budget, sub_nonneg, Law.restrict_expect w (fun φ =>
    ((p.tables G).pull φ).cost (fun u => μ (φ u)))]
  exact hw X μ hμ _ ⟨p, rfl⟩

def sourceGibbs (D : Decoration w X) (h : ∀ φ, (D φ).Positive) (μ : ∀ i, Law (X i)) :
    SourceLaws w X :=
  fun φ => (D φ).gibbsLaw (h φ) (fun u => μ (φ.val u))

def penalty (D : Decoration w X) (h : ∀ φ, (D φ).Positive)
    (μ : ∀ i, Law (X i)) (R : SourceLaws w X) : ℝ :=
  w.restrict.expect fun φ => (R φ).kl (D.sourceGibbs h μ φ)

theorem penalty_nonneg (h : ∀ φ, (D φ).Positive) (hμ : ∀ i, (μ i).Positive)
    (R : SourceLaws w X) : 0 ≤ D.penalty h μ R := by
  refine (w.restrict.expect_const 0).symm.le.trans (w.restrict.expect_mono fun φ => ?_)
  have hp : (D.sourceGibbs h μ φ).Positive := Factors.gibbsLaw_positive (h φ)
    (μ := fun u => μ (φ.val u)) (fun u => hμ (φ.val u))
  exact Law.kl_nonneg (hp.supports _)

def sourceZ (D : Decoration w X) (μ : ∀ i, Law (X i)) (φ : w.Atoms) : ℝ :=
  (D φ).partition (fun u => μ (φ.val u))

theorem source_gap (hF : ∀ i, ∃ j, F.Adj i j)
    (h : ∀ φ, (D φ).Positive) (hμ : ∀ i, (μ i).Positive)
    {p : Joint X} {R : SourceLaws w X} (hR : Minimizes μ p R) (φ : w.Atoms) :
    Real.log (D.sourceZ μ φ) =
      (D φ).logEnergy (p.pull φ.val) - ((p.tables G).pull φ.val).cost (fun u => μ (φ.val u)) +
        (R φ).kl (D.sourceGibbs h μ φ) := by
  rw [← Law.tables_pull p φ.val]
  apply Factors.trial_gap (h φ) hF (μ := fun u => μ (φ.val u))
    (fun u => hμ (φ.val u)) (q := R φ)
  · rw [Law.tables_pull]
    exact (hR φ).1
  · rw [Law.tables_pull]
    exact (hR φ).2

def logGap (D : Decoration w X) (c : ℝ) (x₀ : ∀ i, X i) (μ : ∀ i, Law (X i)) : ℝ :=
  w.restrict.expect (fun φ => Real.log (D.sourceZ μ φ)) -
    c * Real.log ((D.target c x₀).partition μ)

theorem defect (hw : Certificate w c) (hc : 0 < c)
    (hF : ∀ i, ∃ j, F.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j)
    (h : ∀ φ, (D φ).Positive) (hμ : ∀ i, (μ i).Positive) (x₀ : ∀ i, X i)
    (R : SourceLaws w X) :
    let p := (D.target c x₀).gibbsLaw (D.target_positive c x₀ h) μ
    Minimizes μ p R →
      D.logGap c x₀ μ = D.penalty h μ R + budget w c μ p ∧
      0 ≤ D.penalty h μ R ∧ 0 ≤ budget w c μ p := by
  intro p hR
  refine ⟨?_, penalty_nonneg h hμ R, budget_nonneg hw.information hμ p⟩
  have he : Real.log ((D.target c x₀).partition μ) =
      (D.target c x₀).logEnergy p - (p.tables G).cost μ :=
    Factors.log_partition_eq (D.target_positive c x₀ h) hG hμ
  rw [logGap, he, mul_sub, energy_balance hc.ne' x₀ h p]
  simp_rw [source_gap hF h hμ hR]
  rw [Law.expect_add, Law.expect_sub, penalty, budget]
  ring

end Decoration
end
end ETCore
