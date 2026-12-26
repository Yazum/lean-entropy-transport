import Papers.EntropyTransport.Support.Composition

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore
namespace Collapse
variable {V : Type} {G : SimpleGraph V}

/-- On a graph with at least one edge and no isolates, this means that
the whole vertex image consists of the ends of a single edge. -/
def Good (φ : G →g G) : Prop := ∀ a b : Edge G, Edge.image φ a = Edge.image φ b

theorem image_comp (φ ψ : G →g G) (a : Edge G) :
    Edge.image (ψ.comp φ) a = Edge.image ψ (Edge.image φ a) :=
  Subtype.ext (Sym2.map_map (f := φ) (g := ψ) a.val).symm

theorem good_comp {φ ψ : G →g G} (h : Good φ ∨ Good ψ) : Good (ψ.comp φ) := by
  intro a b
  rw [image_comp,image_comp]
  rcases h with h|h
  · rw [h a b]
  · exact h _ _

def bad (φ : G →g G) : ℝ := if Good φ then 0 else 1

theorem nonneg (φ : G →g G) : 0 ≤ bad φ := by unfold bad; split <;> norm_num

theorem bad_comp (φ ψ : G →g G) : bad (ψ.comp φ) ≤ bad ψ * bad φ := by
  by_cases hh : Good φ ∨ Good ψ
  · rw [show bad (ψ.comp φ) = 0 from if_pos (good_comp hh)]
    exact mul_nonneg (nonneg _) (nonneg _)
  · rw [show bad ψ = 1 from if_neg (not_or.mp hh).2,
      show bad φ = 1 from if_neg (not_or.mp hh).1]
    unfold bad
    split <;> norm_num

variable [Fintype V]

theorem contract (u w : Law (G →g G)) :
    (ETCore.compose w u).expect bad ≤ u.expect bad * w.expect bad := by
  rw [ETCore.compose,Law.expect_push,Law.expect_tensor,← Law.expect_mul]
  refine u.expect_mono fun ψ => ?_
  rw [← Law.expect_const_mul]
  exact w.expect_mono fun φ => bad_comp φ ψ

theorem failure_lt {w : Law (G →g G)} {φ : G →g G} (hw : 0 < w.val φ) (h : Good φ) :
    w.expect bad < 1 := by
  rw [← w.expect_const 1]
  refine Finset.sum_lt_sum (fun ψ _ => mul_le_mul_of_nonneg_left ?_ (w.nonneg ψ))
    ⟨φ, mem_univ _, mul_lt_mul_of_pos_left ?_ hw⟩
  · unfold bad
    split <;> norm_num
  · simp [bad,h]

def iter (w : Law (G →g G)) : ℕ → Law (G →g G)
  | 0 => Law.point SimpleGraph.Hom.id
  | n+1 => ETCore.compose (iter w n) w

theorem iterations {w : Law (G →g G)} (hw : Certificate w 1) (n : ℕ) :
    Certificate (iter w n) 1 ∧ (iter w n).expect bad ≤ (w.expect bad)^n := by
  induction n with
  | zero =>
    rw [iter,Law.expect_point,pow_zero]
    refine ⟨Certificate.identity G,?_⟩
    unfold bad
    split <;> norm_num
  | succ n ih =>
    rw [iter,pow_succ']
    refine ⟨by simpa only [one_mul] using ih.1.compose hw zero_le_one,?_⟩
    exact (contract w _).trans (mul_le_mul_of_nonneg_left ih.2
      ((w.expect_const 0).symm.le.trans (w.expect_mono nonneg)))
end Collapse

#print axioms Collapse.good_comp
#print axioms Collapse.failure_lt
#print axioms Collapse.iterations
end
end EntropyTransport
