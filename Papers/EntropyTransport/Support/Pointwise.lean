import Papers.EntropyTransport.Support.TaggedBounds
import Papers.EntropyTransport.Support.TypeEvents
import Papers.EntropyTransport.Support.VertexBound

open scoped Classical Topology
open Filter ETBase

namespace ETCore
noncomputable section

private theorem le_of_log_error {a b : ℝ} (A B : ℝ) {d : ℕ} (hd : 0 < d)
    (h : ∀ n : ℕ, 0 < n → d ∣ n →
      (n : ℝ) * (a - b) ≤ A + B * Real.log ((n : ℝ) + 1)) : a ≤ b := by
  have hl : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [typeError, Nat.cast_one, one_mul] using
      (show Tendsto (fun n => typeError 1 n) atTop (𝓝 0) from typeError_tendsto 1)
  have ha : Tendsto (fun n : ℕ => A / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := ha.add (hl.const_mul B)
  rw [mul_zero, add_zero] at ht
  by_contra! hbad
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (sub_pos.mpr hbad)))
  let n := d * (N+1)
  have hn : 0 < n := Nat.mul_pos hd (Nat.succ_pos _)
  have hh : A / n + B * (Real.log ((n : ℝ) + 1) / n) < a - b :=
    hN n ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hd))
  rw [← mul_div_assoc, ← add_div, div_lt_iff₀ (Nat.cast_pos.mpr hn), mul_comm (a-b)] at hh
  exact hh.not_ge (h n hn (dvd_mul_right d _))

variable {U V J : Type} [Fintype U] [Fintype V] [Nonempty V] [Fintype J] [Nonempty J]
variable {F : SimpleGraph U} {G : SimpleGraph V} {c : ℝ}
variable {X : V → Type} [∀ i, Fintype (X i)]

theorem Compares.tagged_bound (h : Compares F G c) (hc : 0 < c)
    (hv : (Fintype.card U : ℝ) ≤ c * Fintype.card V)
    (w : J → ∀ i, X i) {m : ℝ}
    (hm : ∀ φ : F →g G, (((empirical w).tables G).pull φ).maxEntropy ≤ m) :
    (Fintype.card J : ℝ) *
      (c * ((empirical w).entropy - Fintype.card V * (empirical w).maxSingle) -
        (m - Fintype.card U * (empirical w).maxSingle)) ≤
      (Real.log (Fintype.card (F →g G)) +
        (c * Fintype.card V - Fintype.card U) * Real.log (Fintype.card V)) +
      (Tagged.alphabetBudget F G X + c * Fintype.card (∀ i, X i)) *
        Real.log ((Fintype.card J : ℝ) + 1) := by
  letI := h.nonempty
  letI := Tagged.nonempty w
  obtain ⟨v⟩ := (inferInstance : Nonempty (WordTypeClass w))
  have hg : Nonempty (G →g Tagged.graph G w) := ⟨Tagged.select G v⟩
  have hi := (comparison_iff_log F G (Tagged.graph G w) c (h.hom _ hg) hg).mp (h.finite _)
  have ho := mul_le_mul_of_nonneg_left (Tagged.log_order_upper w) (sub_nonneg.mpr hv)
  have hl := mul_le_mul_of_nonneg_left (Tagged.log_target_lower G w) hc.le
  have hu := Tagged.log_source_upper F G w hm
  linarith only [hi, ho, hl, hu]

theorem Compares.pointwise (h : Compares F G c) (hc : 0 < c)
    (hF : ∀ i, ∃ j, F.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j) : Pointwise F G c := by
  have hv := h.vertex_bound hF hG
  refine ⟨hv, ?_⟩
  intro X _ p hp
  letI := h.nonempty
  let M := fun φ : F →g G => ((p.tables G).pull φ).maxEntropy
  obtain ⟨φ, _, hmax⟩ := Finset.univ.exists_max_image M Finset.univ_nonempty
  refine ⟨φ, ?_⟩
  obtain ⟨d, hd, hlen⟩ := hp.exact_lengths
  apply le_of_log_error
    (Real.log (Fintype.card (F →g G)) +
      (c * Fintype.card V - Fintype.card U) * Real.log (Fintype.card V))
    (Tagged.alphabetBudget F G X + c * Fintype.card (∀ i, X i)) hd
  intro n hn hdn
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨w, hw⟩ := hlen n hdn
  have hm : ∀ ψ : F →g G, (((empirical w).tables G).pull ψ).maxEntropy ≤ M φ := by
    rw [hw]
    exact fun ψ => hmax ψ (Finset.mem_univ _)
  simpa only [Fintype.card_fin, hw, M] using h.tagged_bound hc hv w hm

theorem pointwise_iff (F : SimpleGraph U) (G : SimpleGraph V) (hc : 0 < c)
    (hF : ∀ i, ∃ j, F.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j) :
    Compares F G c ↔ Pointwise F G c :=
  ⟨fun h => h.pointwise hc hF hG, fun h => h.compares hc⟩

end
end ETCore
