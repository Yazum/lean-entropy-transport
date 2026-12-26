import Papers.EntropyTransport.Support.Composition
import Papers.EntropyTransport.Support.RationalLaw

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore ETBase

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
    {F : SimpleGraph U} {G : SimpleGraph V} {J : SimpleGraph W}
    {c d : ℝ} {w : Law (F →g G)} {u : Law (G →g J)}

/-- At vertex balance, the very same law works for the pointwise test,
even when the input law does not itself maximize extension entropy. -/
theorem balanced_maximum (hw : Certificate w c)
    (hF : ∀ i, ∃ j, F.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j)
    (he : (Fintype.card U : ℝ) = c * Fintype.card V)
    {X : V → Type} [∀ i, Fintype (X i)] (p : Joint X) :
    c * (p.tables G).maxEntropy ≤
      w.expect (fun φ => ((p.tables G).pull φ).maxEntropy) := by
  obtain ⟨x,_⟩ := p.exists_pos
  letI (i : V) : Nonempty (X i) := ⟨x i⟩
  let μ := fun i => Law.uniform (X i)
  have hu : ∀ i, (μ i).Positive := fun i a => uniformFiniteWeight_pos a
  have hp : p ∈ (p.tables G).extensions := rfl
  have sat := w.load_saturated (f := fun (φ : F →g G) v => φ v) hw.vertex he
  let b := fun i => (p.single i).entropy + (p.single i).kl (μ i)
  have hs (φ : F →g G) : ((p.tables G).pull φ).cost (fun v => μ (φ v)) +
      ((p.tables G).pull φ).maxEntropy = ∑ v, b (φ v) := by
    rw [EdgeTables.cost_add_maxEntropy (EdgeTables.pull_mem hp φ) hF (fun v => hu (φ v))]
    simp only [Law.marginalCost, Law.pull_single, b]
  have hr := w.load_sum (fun (φ : F →g G) v => φ v) b
  simp_rw [sat, ← Finset.mul_sum, ← hs, Law.expect_add] at hr
  change c * p.marginalCost μ = _ at hr
  rw [← EdgeTables.cost_add_maxEntropy hp hG hu, mul_add] at hr
  linarith only [hr, hw.information X μ hu (p.tables G) ⟨p,hp⟩]

theorem balanced_average (hw : Certificate w c) (hc : 0 ≤ c)
    (hF : ∀ i, ∃ j, F.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j)
    (he : (Fintype.card U : ℝ) = c * Fintype.card V)
    {X : V → Type} [∀ i, Fintype (X i)] (p : Joint X) :
    c * p.entropy ≤ w.expect (fun φ => ((p.tables G).pull φ).maxEntropy) :=
  (mul_le_mul_of_nonneg_left (EdgeTables.entropy_le (β := p.tables G) (p := p) rfl) hc).trans
    (balanced_maximum hw hF hG he p)

/-- Composition directly on positive colored partition tests. -/
theorem colored_compose (hw : PartitionTransport w c)
    (hu : PartitionTransport u d) (hc : 0 ≤ c) :
    PartitionTransport (ETCore.compose w u) (c*d) := by
  intro X _ μ A ha
  rw [ETCore.compose, Law.expect_push, Law.expect_tensor, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hu X μ A ha) hc).trans ?_
  rw [← Law.expect_const_mul]
  apply u.expect_mono
  intro ψ
  exact hw (fun v => X (ψ v)) (fun v => μ (ψ v)) (A.pull ψ) (ha.pull ψ)

#print axioms balanced_maximum
#print axioms balanced_average
#print axioms colored_compose
end
end EntropyTransport
