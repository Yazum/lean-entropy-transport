import Papers.EntropyTransport.Support.LoadDefect

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore ETCore.Decoration

variable {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}
    {X : V → Type} [∀ i, Fintype (X i)] {w : Law (F →g G)} {c : ℝ}
    {μ : ∀ i, Law (X i)} {D : Decoration w X}

/-- Positive finite data. The source Gibbs laws themselves must be optimal
extensions of the prescribed edge tables, and this and budget tightness
already suffice for equality. -/
theorem independent_equality (hw : Certificate w c) (hc : 0 < c)
    (hF : ∀ i, ∃ j, F.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j)
    (h : ∀ φ, (D φ).Positive) (hμ : ∀ i, (μ i).Positive) (x₀ : ∀ i, X i) :
    let p := (D.target c x₀).gibbsLaw (D.target_positive c x₀ h) μ
    D.logGap c x₀ μ = 0 ↔ budget w c μ p = 0 ∧
      Minimizes μ p (D.sourceGibbs h μ) ∧
      ∀ (φ : w.Atoms) (i : U), (D.sourceGibbs h μ φ).single i = p.single (φ.val i) := by
  intro p
  constructor
  · intro he
    obtain ⟨R, hR⟩ := exists_minimizers w p hμ
    obtain ⟨hd, ha, hb⟩ := defect hw hc hF hG h hμ x₀ R hR
    obtain ⟨hz, ht⟩ := (add_eq_zero_iff_of_nonneg ha hb).mp (hd.symm.trans he)
    rw [(penalty_zero_iff h hμ R).mp hz] at hR
    refine ⟨ht,hR,fun φ i => ?_⟩
    exact (EdgeTables.single_eq (hR φ).1
      (EdgeTables.pull_mem (β := p.tables G) (p := p) rfl φ.val) hF i).trans
      (p.pull_single φ.val i)
  · rintro ⟨ht,hR,_⟩
    rw [(defect hw hc hF hG h hμ x₀ _ hR).1, (penalty_zero_iff h hμ _).mpr rfl]
    exact (zero_add _).trans ht

#print axioms independent_equality
end
end EntropyTransport
