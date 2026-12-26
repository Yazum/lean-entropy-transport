import Papers.EntropyTransport.Support.FewOrbits
import Papers.EntropyTransport.Support.Comparison

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open scoped Topology
open ETCore ETCore.Padded ETBase Filter

variable {U V T : Type} [Fintype U] [Fintype V] [Fintype T]
    {F : SimpleGraph U} {G : SimpleGraph V} {c : ℝ}

def Failure (F : SimpleGraph U) (G : SimpleGraph V) (c : ℝ) (Y : SimpleGraph T) :=
  homDensity F Y < homDensity G Y ^ c ∧
  (∃ i : G ↪g Y, ∃ r : Y →g G, ∀ v, r (i v) = v) ∧
  vertexOrbitCount Y ≤ vertexOrbitCount G + 1 ∧ edgeOrbitCount Y ≤ edgeOrbitCount G

theorem strict_padded [Nonempty V] [Nonempty T] (hc : 0 < c) (K : SimpleGraph T)
    (h : homDensity F K < homDensity G K ^ c) :
    ∃ n, Failure F G c (witness G K n) := by
  have hg : 0 < homDensity G K := by
    by_contra! hn
    rw [le_antisymm hn (homDensity_nonneg _ _),Real.zero_rpow hc.ne'] at h
    exact h.not_ge (homDensity_nonneg _ _)
  have hk := (homCount_pos_iff G K).mpr ((homDensity_pos_iff G K).mp hg)
  letI := (homCount_pos_iff G K).mp hk
  obtain ⟨_,hs,ht,_⟩ := few_orbits G K hk
  obtain ⟨n,hn⟩ := ((ht.rpow_const (Or.inr hc.le)).eventually (lt_mem_nhds h)).exists
  refine ⟨n,?_,hs n⟩
  by_contra! he
  have hu := root_upper (repeated G K (Fin (n+1))) F
  have hm := Real.rpow_le_rpow (Real.rpow_nonneg (homDensity_nonneg _ _) c) he
    (inv_nonneg.mpr (Nat.cast_nonneg (length G K n)))
  rw [← Real.rpow_mul (homDensity_nonneg _ _),mul_comm,Real.rpow_mul (homDensity_nonneg _ _)] at hm
  exact (not_lt_of_ge (hm.trans hu)) hn

/-- One finite counterexample, with the two orbit bounds and an induced retract
on this very host. The exponent and source are unchanged. -/
theorem few_orbit_failure [Nonempty V] (hc : 0 < c) (h : ¬ Compares F G c) :
    ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T) (Y : SimpleGraph T), Failure F G c Y := by
  by_contra hn
  apply h
  apply compares_of_finite hc.le
  intro T _ _ K
  by_contra! he
  obtain ⟨n,hf⟩ := strict_padded hc K he
  exact hn ⟨Vertices G K n,inferInstance,inferInstance,witness G K n,hf⟩

#print axioms strict_padded
#print axioms few_orbit_failure
end
end EntropyTransport
