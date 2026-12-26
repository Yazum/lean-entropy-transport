import Papers.EntropyTransport.Base

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore ETBase

variable {V U J : Type} [Fintype V] [Fintype U] [Fintype J] {F : SimpleGraph U}
    {G : SimpleGraph V} {c : ℝ}

/-- The missing side of the order estimate. Use a largest single-site
entropy and include its entire type class in the tagged host. -/
theorem log_order_lower [Nonempty V] [Nonempty J] {X : V → Type}
    [∀ i, Fintype (X i)] (w : J → ∀ i, X i) :
    ∃ i : V, Fintype.card J * (empirical w).maxSingle -
      Fintype.card (X i) * Real.log ((Fintype.card J : ℝ) + 1) ≤
        Real.log (Fintype.card (Tagged w)) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := V))
    (fun i => ((empirical w).single i).entropy)
  refine ⟨i,?_⟩
  let f : WordTypeClass (fun t => w t i) → Tagged w := fun v => ⟨i,v⟩
  have hf : Function.Injective f := by
    intro a b h
    exact eq_of_heq (Sigma.mk.inj h).2
  have h := Real.log_le_log (div_pos (Real.exp_pos _) (by positivity))
    ((type_card_bounds (fun t => w t i)).1.trans
      (Nat.cast_le.mpr (Fintype.card_le_of_injective f hf)))
  rw [Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp, Real.log_pow] at h
  rw [Law.maxSingle,hi,Law.single,empirical_push]
  exact h

/-- Restricting the colored tests to strictly positive reference measures
does not change the witness set, even at a fixed distribution. -/
def Colored (w : Law (F →g G)) (c : ℝ) : Prop :=
  ∀ (X : V → Type) [∀ i, Fintype (X i)] (μ : ∀ i, Law (X i)),
    (∀ i, (μ i).Positive) → ∀ A : Factors G X, A.Test →
      c * Real.log (A.partition μ) ≤
        w.expect (fun φ => Real.log ((A.pull φ).partition (fun u => μ (φ u))))

theorem colored_iff (hF : ∀ i, ∃ j, F.Adj i j)
    (hG : ∀ i, ∃ j, G.Adj i j) (w : Law (F →g G)) :
    Colored w c ↔ Certificate w c := by
  rw [← partitionTransport_iff_certificate hF hG]
  exact ⟨fun h => partitionTransport_of_positive h, fun h X _ μ _ => h X μ⟩

theorem criteria [Nonempty V] (hc : 0 < c)
    (hF : ∀ i, ∃ j, F.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j) :
    (Compares F G c ↔ Pointwise F G c) ∧
    (Compares F G c ↔ ∃ w : Law (F →g G), Certificate w c) ∧
    (Compares F G c ↔ ∃ w : Law (F →g G), Colored w c) ∧
    (∀ w : Law (F →g G), Colored w c ↔ Certificate w c) := by
  have ht := compares_iff_certificate hc hF hG
  exact ⟨pointwise_iff F G hc hF hG, ht, ht.trans
    (exists_congr fun w => (colored_iff hF hG w).symm), colored_iff hF hG⟩

#print axioms log_order_lower
#print axioms colored_iff
#print axioms criteria
end
end EntropyTransport
