import Papers.EntropyTransport.Collapse
import Papers.EntropyTransport.Support.Geometric

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore Filter
open scoped Topology
namespace Collapse
variable {V : Type} [Fintype V] {G : SimpleGraph V} {w : Law (G →g G)}

theorem concentration (hG : ∀ i, ∃ j, G.Adj i j) (hw : Certificate w 1)
    {φ : G →g G} (hwφ : 0 < w.val φ) (hφ : Good φ) :
    ∃ u : Law (G →g G), Certificate u 1 ∧ (∀ ψ : u.Atoms, Good ψ.val) ∧
      ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (iter w ∘ k) atTop (𝓝 u) := by
  have hc : IsClosed {u : Law (G →g G) | Certificate u 1} := by
    have he : {u : Law (G →g G) | Certificate u 1} =
        Subtype.val ⁻¹' (feasible G G 1) := by
      ext u
      exact ((mem_feasible u).trans (partitionTransport_iff_certificate hG hG)).symm
    rw [he]
    exact (feasible_closed G G 1).preimage continuous_subtype_val
  have hseq : ∀ n : ℕ, iter w n ∈ {u : Law (G →g G) | Certificate u 1} :=
    fun n => (iterations hw n).1
  obtain ⟨u,hu,k,hk,ht⟩ := hc.isCompact.tendsto_subseq hseq
  have hb (v : Law (G →g G)) : 0 ≤ v.expect bad :=
    (v.expect_const 0).symm.le.trans (v.expect_mono nonneg)
  have hlim : Tendsto (fun n => (iter w n).expect bad) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (hb w) (failure_lt hwφ hφ))
      (fun n => hb _) (fun n => (iterations hw n).2)
  have he : u.expect bad = 0 :=
    tendsto_nhds_unique (((Law.continuous_expect bad).tendsto u).comp ht)
      (hlim.comp hk.tendsto_atTop)
  refine ⟨u,hu,?_,k,hk,ht⟩
  intro ψ
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := univ)
    (fun x _ => mul_nonneg (u.nonneg x) (nonneg x))).mp he ψ.val (mem_univ _)
  by_contra hh
  exact ψ.property.ne' (by simpa [bad,hh] using hz)

theorem edge_uniform (hw : Certificate w 1) (hall : ∀ φ : w.Atoms, Good φ.val)
    (e b : Edge G) :
    w.restrict.expect (fun φ => if Edge.image φ.val e = b then (1:ℝ) else 0) =
      1 / (Fintype.card (Edge G) : ℝ) := by
  haveI : Nonempty (Edge G) := ⟨e⟩
  apply (eq_div_iff (by positivity : (Fintype.card (Edge G) : ℝ) ≠ 0)).mpr
  have he := hw.balanced (by simp) b
  unfold edgeLoad Law.load at he
  refine Eq.trans ?_ he
  rw [← Law.restrict_expect w, ← Law.expect_mul]
  apply Law.expect_congr
  intro φ _
  simp only [hall φ _ e,Finset.sum_const,card_univ,nsmul_eq_mul]
  ring
end Collapse

#print axioms Collapse.concentration
#print axioms Collapse.edge_uniform
end
end EntropyTransport
