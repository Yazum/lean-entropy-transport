import Papers.EntropyTransport.Support.Regularization

open scoped Classical
open ETBase

namespace ETCore
noncomputable section

variable {U V T : Type} [Fintype U] [Fintype V] [Fintype T] [Nonempty T]
variable {F : SimpleGraph U} {G : SimpleGraph V} {w : Law (F →g G)} {c : ℝ}

namespace Factors

def adjacency (F : SimpleGraph U) (K : SimpleGraph T) : Factors F (fun _ => T) where
  vertex _ _ := 1
  kernel _ _ _ x y := if K.Adj x y then 1 else 0
  transpose _ _ _ _ _ := by simp only [K.adj_comm]

omit [Fintype U] [Fintype T] [Nonempty T] in
theorem adjacency_bounds (F : SimpleGraph U) (K : SimpleGraph T) :
    (adjacency F K).Nonnegative ∧ (adjacency F K).Bounded := by
  refine ⟨⟨fun _ _ => zero_le_one, ?_⟩, fun _ _ => le_rfl, ?_⟩ <;>
    intro i j e a b <;> simp only [adjacency] <;> split <;> simp

omit [Fintype T] [Nonempty T] in
theorem adjacency_weight (F : SimpleGraph U) (K : SimpleGraph T) (x : U → T) :
    (adjacency F K).weight x = if ∀ i j, F.Adj i j → K.Adj (x i) (x j) then 1 else 0 := by
  rw [weight, show (∏ i, (adjacency F K).vertex i (x i)) = 1 from
    Finset.prod_eq_one (fun _ _ => rfl), one_mul]
  split_ifs with h
  · exact Finset.prod_eq_one fun e _ => if_pos (h _ _ e.adj)
  · push Not at h
    obtain ⟨i, j, hij, hn⟩ := h
    let e : Edge F := ⟨s(i, j), hij⟩
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    rw [edge_eq _ _ e hij rfl]
    exact if_neg hn

theorem adjacency_partition (F : SimpleGraph U) (K : SimpleGraph T) :
    (adjacency F K).partition (fun _ => Law.uniform T) = homDensity F K := by
  simp only [partition, Law.expect, finiteExpectation, Law.independent_apply, Law.uniform,
    uniformFiniteWeight, Finset.prod_const, Finset.card_univ, adjacency_weight,
    ← Finset.mul_sum, ← homCount_eq_sum, homDensity, Nat.card_eq_fintype_card,
    inv_pow, mul_one, div_eq_mul_inv, mul_comm]

end Factors

theorem PartitionTransport.finite (h : PartitionTransport w c) (hc : 0 < c)
    (K : SimpleGraph T) : homDensity G K ^ c ≤ homDensity F K := by
  rcases (homDensity_nonneg G K).eq_or_lt with hz | hp
  · rw [← hz, Real.zero_rpow hc.ne']
    exact homDensity_nonneg F K
  have hp' : 0 < (Factors.adjacency G K).partition (fun _ => Law.uniform T) := by
    rwa [Factors.adjacency_partition]
  obtain ⟨hn, hb⟩ := Factors.adjacency_bounds G K
  have hi := h.nonnegative _ (fun _ _ => rfl) hn hb hp'
  have hf : 0 < (Factors.adjacency F K).partition (fun _ => Law.uniform T) := by
    obtain ⟨φ, _⟩ := w.exists_pos
    exact hn.partition_pos_pull hp' φ
  change c * Real.log ((Factors.adjacency G K).partition (fun _ => Law.uniform T)) ≤
    w.expect (fun _ => Real.log ((Factors.adjacency F K).partition (fun _ => Law.uniform T))) at hi
  rw [Factors.adjacency_partition, Factors.adjacency_partition, Law.expect_const] at hi
  rw [Factors.adjacency_partition] at hf
  rwa [← Real.log_le_log_iff (Real.rpow_pos_of_pos hp c) hf, Real.log_rpow hp]

theorem PartitionTransport.compares (h : PartitionTransport w c) (hc : 0 < c) :
    Compares F G c := compares_of_finite hc.le fun _ _ _ K => h.finite hc K

theorem compares_iff_transport [Nonempty V] (hc : 0 < c) :
    Compares F G c ↔ ∃ w : Law (F →g G), PartitionTransport w c :=
  ⟨fun h => h.transport hc.le, fun ⟨_, h⟩ => h.compares hc⟩

end
end ETCore
