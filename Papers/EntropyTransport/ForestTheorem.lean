import Papers.EntropyTransport.ForestCriterion
import Papers.EntropyTransport.Separation
import Papers.EntropyTransport.InfiniteSwitch

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore MeasureTheory
namespace Switch
variable {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}

/-- The entropy-vector criterion, allowing the two alphabets to differ. -/
theorem determines_iff (φ : F →g G) (hF : ∀ i, ∃ j, F.Adj i j) :
    Determines φ ↔ F.IsAcyclic := by
  refine ⟨?_,forest_determines φ hF⟩
  intro h
  by_contra hn
  exact (separates hn φ).ne' (h (plus V) (minus V) same_vector)

/-- Both witnesses are restrictions of fixed exchangeable processes.
The laws are chosen before the finite graph, the map and its weights. -/
theorem witnesses :
    ∃ P Q : Measure (ℕ → Fin 16), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      (∀ (V : Type) [Fintype V] (f : V → ℕ), Function.Injective f →
        P.map (fun x => x ∘ f) = (plus V).asFinite.toMeasure ∧
        Q.map (fun x => x ∘ f) = (minus V).asFinite.toMeasure) ∧
      (∀ (V : Type) [Fintype V], (∀ i : V, (plus V).single i = Law.uniform (Fin 16) ∧
        (minus V).single i = Law.uniform (Fin 16)) ∧
        ∀ S : Finset V, (plus V).H S = (minus V).H S) ∧
      ∀ (U V : Type) [Fintype U] [Fintype V] (F : SimpleGraph U) (G : SimpleGraph V),
        ¬ F.IsAcyclic → ∀ φ : F →g G, optimum φ (minus V) < optimum φ (plus V) := by
  obtain ⟨P,hP,hp⟩ := infinite_joint (i := 0) (j := 2) rfl
  obtain ⟨Q,hQ,hq⟩ := infinite_joint (i := 1) (j := 1) rfl
  exact ⟨P,Q,hP,hQ,fun V _ f hf => ⟨hp V f hf,hq V f hf⟩,
    fun _ _ => ⟨fun i => ⟨joint_single i (i := 0) (j := 2) rfl,
      joint_single i (i := 1) (j := 1) rfl⟩,same_vector⟩,
    fun _ _ _ _ _ _ hn φ => separates hn φ⟩

end Switch

#print axioms Switch.determines_iff
#print axioms Switch.witnesses
end
end EntropyTransport
