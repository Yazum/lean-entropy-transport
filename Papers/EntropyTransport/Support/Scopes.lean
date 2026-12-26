import Papers.EntropyTransport.Support.Extension
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open scoped Classical
open ETBase

namespace ETCore
noncomputable section

variable {V : Type} {s : Finset (Finset V)} {A B : Finset V}

namespace Scopes

end Scopes

variable [Fintype V] {X : V → Type} [∀ i, Fintype (X i)]

namespace Law

def H (p : Joint X) (A : Finset V) : ℝ := (p.marginal A).entropy

@[simp] theorem H_empty (p : Joint X) : p.H ∅ = 0 :=
  entropyVector_empty _ p.mass id

@[simp] theorem H_univ (p : Joint X) : p.H Finset.univ = p.entropy := by
  apply entropy_push_injective
  intro x y he
  funext i
  exact congrFun he ⟨i, Finset.mem_univ i⟩

theorem H_submod (p : Joint X) (A B : Finset V) :
    p.H (A ∪ B) + p.H (A ∩ B) ≤ p.H A + p.H B := by
  have h := entropyVector_conditional_subadditivity p.nonneg id A B (A ∩ B)
  rw [Finset.union_eq_left.mpr Finset.inter_subset_left,
      Finset.union_eq_left.mpr Finset.inter_subset_right,
      Finset.union_eq_left.mpr (Finset.inter_subset_left.trans Finset.subset_union_left)] at h
  exact (le_sub_iff_add_le.mp (sub_nonneg.mp h))

end Law

namespace Scopes

variable {p q : Joint X}

end Scopes
end
end ETCore
