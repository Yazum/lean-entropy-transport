import Papers.EntropyTransport.Support.Regularization

open scoped Classical Topology
open Filter ETBase

namespace ETCore
noncomputable section

variable {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}
variable {X : V → Type} [∀ i, Fintype (X i)] {w : Law (F →g G)} {c : ℝ}

def InformationTransport (w : Law (F →g G)) (c : ℝ) : Prop :=
  ∀ (X : V → Type) [∀ i, Fintype (X i)] (μ : ∀ i, Law (X i)),
    (∀ i, (μ i).Positive) → ∀ β : EdgeTables G X, β.Compatible →
    w.expect (fun φ => (β.pull φ).cost (fun u => μ (φ u))) ≤ c * β.cost μ

local instance (priority := high) typeFinEq (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

theorem EdgeTables.typePartition_pull (μ : ∀ i, Law (X i)) {β : EdgeTables G X}
    (hb : β.Compatible) (n : ℕ) (φ : F →g G) :
    (β.pull φ).typePartition (hb.pull φ) (fun u => μ (φ u)) n =
      ((β.typeFactors hb n).pull φ).partition (fun u => (μ (φ u)).iid (Fin (n+1))) := rfl

private theorem scale_log {I : Type} [Fintype I] (p : Law I) (f : I → ℝ)
    (a c r : ℝ) (hr : 0 ≤ r) (h : c * a ≤ p.expect f) :
    p.expect (fun i => -f i / r) ≤ c * (-a / r) := by
  unfold Law.expect finiteExpectation at h ⊢
  simp only [← mul_div_assoc, mul_neg, ← Finset.sum_div, Finset.sum_neg_distrib]
  exact div_le_div_of_nonneg_right (neg_le_neg h) hr

theorem PartitionTransport.type_bound (h : PartitionTransport w c)
    (μ : ∀ i, Law (X i)) {β : EdgeTables G X} (hb : β.Compatible) (n : ℕ)
    (hp : 0 < β.typePartition hb μ n) :
    w.expect (fun φ => -Real.log ((β.pull φ).typePartition (hb.pull φ)
      (fun u => μ (φ u)) n) / ((n+1 : ℕ) : ℝ)) ≤
      c * (-Real.log (β.typePartition hb μ n) / ((n+1 : ℕ) : ℝ)) := by
  obtain ⟨hn, ht⟩ := EdgeTables.typeFactors_bounds hb n
  apply scale_log w (fun φ =>
    Real.log ((β.pull φ).typePartition (hb.pull φ) (fun u => μ (φ u)) n))
    _ _ _ (by positivity)
  simp_rw [EdgeTables.typePartition_pull μ hb n]
  exact h.nonnegative (fun i => (μ i).iid (Fin (n+1)))
    (A := β.typeFactors hb n) (fun _ _ => rfl) hn ⟨fun _ _ => le_rfl, ht⟩ hp

theorem PartitionTransport.information (h : PartitionTransport w c) :
    InformationTransport w c := by
  intro X _ μ hμ β hb
  obtain ⟨hp, ht⟩ := hb.type_realization hμ
  have hs (φ : F →g G) := ((hb.pull φ).type_realization
    (μ := fun u => μ (φ u)) (fun u => hμ (φ u))).2
  refine le_of_tendsto_of_tendsto
    (tendsto_finsetSum Finset.univ fun φ _ => (hs φ).const_mul (w.val φ))
    (ht.const_mul c) ?_
  exact hp.mono fun n hn => h.type_bound μ hb n hn

end
end ETCore
