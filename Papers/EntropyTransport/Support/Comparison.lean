import Papers.EntropyTransport.Support.GraphonApproximation
import Papers.EntropyTransport.Support.GraphonDefinitions
import Papers.EntropyTransport.Support.FiniteHostGraphon
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open scoped Classical Topology
open ETBase Filter

namespace ETCore
noncomputable section

variable {U V T : Type} [Fintype U] [Fintype V] [Fintype T]
variable {F : SimpleGraph U} {G : SimpleGraph V} {c : ℝ}

def Compares (F : SimpleGraph U) (G : SimpleGraph V) (c : ℝ) : Prop :=
  ∀ W : Graphon, W.homDensity G ^ c ≤ W.homDensity F

theorem Compares.finite (h : Compares F G c) [Nonempty T] (K : SimpleGraph T) :
    homDensity G K ^ c ≤ homDensity F K := by
  obtain ⟨W, hW⟩ := Graphon.exists_represents_finite K
  simpa only [hW] using h W

theorem compares_of_finite (hc : 0 ≤ c)
    (h : ∀ (T : Type) [Fintype T] [Nonempty T] (K : SimpleGraph T),
      homDensity G K ^ c ≤ homDensity F K) : Compares F G c := by
  intro W
  let X : Bool → Type := fun b => match b with | false => U | true => V
  letI (b : Bool) : Fintype (X b) := by cases b <;> dsimp only [X] <;> infer_instance
  let J : ∀ b, SimpleGraph (X b) := fun b => by cases b; exact F; exact G
  obtain ⟨n, K, hK⟩ := W.exists_finite_approx_sequence J
  exact le_of_tendsto_of_tendsto' ((hK true).rpow_const (Or.inr hc)) (hK false)
    (fun j => h (Fin (n j + 1)) (K j))

theorem log_homDensity [Nonempty T] (F : SimpleGraph U) (K : SimpleGraph T)
    (h : Nonempty (F →g K)) :
    Real.log (homDensity F K) =
      Real.log (homCount F K) - Fintype.card U * Real.log (Fintype.card T) := by
  have hp : 0 < (homCount F K : ℝ) := by exact_mod_cast (homCount_pos_iff F K).mpr h
  have ht : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [homDensity, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Real.log_div hp.ne'
    (pow_pos ht _).ne', Real.log_pow]

theorem comparison_iff_log [Nonempty T] (F : SimpleGraph U) (G : SimpleGraph V)
    (K : SimpleGraph T) (c : ℝ) (hf : Nonempty (F →g K)) (hg : Nonempty (G →g K)) :
    homDensity G K ^ c ≤ homDensity F K ↔
      c * (Real.log (homCount G K) - Fintype.card V * Real.log (Fintype.card T)) ≤
        Real.log (homCount F K) - Fintype.card U * Real.log (Fintype.card T) := by
  have hp := (homDensity_pos_iff G K).mpr hg
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hp c) ((homDensity_pos_iff F K).mpr hf),
    Real.log_rpow hp, log_homDensity F K hf, log_homDensity G K hg]

theorem Compares.hom (h : Compares F G c) [Nonempty T] (K : SimpleGraph T)
    (hg : Nonempty (G →g K)) : Nonempty (F →g K) :=
  (homDensity_pos_iff F K).mp ((Real.rpow_pos_of_pos ((homDensity_pos_iff G K).mpr hg) c).trans_le
    (h.finite K))

theorem Compares.nonempty [Nonempty V] (h : Compares F G c) : Nonempty (F →g G) :=
  h.hom G ⟨SimpleGraph.Hom.id⟩

end
end ETCore
