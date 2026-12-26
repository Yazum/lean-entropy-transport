import Papers.EntropyTransport.SignedSwitch

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore ETCore.Forest
namespace Switch
variable {V : Type} [Fintype V] {G : SimpleGraph V} {C : Finset V}

theorem edges_zero (G : SimpleGraph V) (h : 3 ≤ C.card) :
    ∑ s, direction C s * ((active G s).card : ℝ) = 0 := by
  have he (s : V → Bool) : ((active G s).card : ℝ) =
      ∑ e : ETCore.Edge G, if s e.src = true ∧ s e.dst = true then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp [active]
  simp_rw [he, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun e _ =>
    pair_zero h e.src e.dst (fun z => if z.1 = true ∧ z.2 = true then 1 else 0)

theorem gain (hc : C.card = G.girth) (h : 3 ≤ C.card)
    (he : (active G (marked C)).card + cc (active G (marked C)) = Fintype.card V + 1) :
    ∑ s, direction C s * (cc (active G s) : ℝ) = 1 := by
  let d := fun s => ((active G s).card : ℝ) + cc (active G s) - Fintype.card V
  have hs : ∑ s, direction C s * d s = 1 := by
    rw [test_direction C d, sum_eq_single C]
    · have hx : d (marked C) = 1 := by
        unfold d
        rw [← Nat.cast_add,he,Nat.cast_add,Nat.cast_one]
        ring
      rw [hx]
      simp [parity]
    · intro S hS hn
      have hl := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hS,hn⟩)
      rw [hc] at hl
      have hx : d (marked S) = 0 := by
        unfold d
        rw [← Nat.cast_add,card_add_cc (small_forest hl),sub_self]
      rw [hx,mul_zero]
    · simp
  simp only [d,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,edges_zero G h,
    ← Finset.sum_mul,mass_zero h,zero_mul,sub_zero,zero_add] at hs
  exact hs
end Switch

#print axioms Switch.edges_zero
#print axioms Switch.gain
end
end EntropyTransport
