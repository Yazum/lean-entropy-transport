import Papers.EntropyTransport.FiniteNorm

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore ETBase ETKernel
namespace Collapse

variable {V : Type} [Fintype V] {G : SimpleGraph V}

structure Sides (G : SimpleGraph V) where
  side : V → Bool
  diff : ∀ {i j}, G.Adj i j → side i ≠ side j

def cross : SymmetricKernel Bool :=
  ⟨fun a b => if a = b then 0 else 1,fun a b => by simp only [eq_comm (a := a)]⟩

theorem bipartite (hw : WeaklyNorming G) (e : Edge G) : Nonempty (Sides G) := by
  haveI : Nonempty (Edge G) := ⟨e⟩
  by_contra hn
  let p := Law.uniform Bool
  have hz : finiteDensity G p.asFinite cross = 0 := by
    unfold finiteDensity
    apply sum_eq_zero
    intro x _
    have h : ∃ i j, G.Adj i j ∧ x i = x j := by
      by_contra! h
      exact hn ⟨⟨x,fun a => h _ _ a⟩⟩
    obtain ⟨i,j,hij,hx⟩ := h
    rw [prod_eq_zero (show s(i,j) ∈ G.edgeFinset from SimpleGraph.mem_edgeFinset.mpr hij) (by
      rw [SymmetricKernel.edgeValue_mk]; simp [cross,hx]),mul_zero]
  have hr : finiteRoot G p cross = 0 := by rw [finiteRoot,hz,Real.zero_rpow (by positivity)]
  have hp : p.Positive := uniformFiniteWeight_pos
  have hc := finite_definite hw p cross (by intro x y; unfold cross; dsimp; split <;> norm_num)
    hr false true (hp _) (hp _)
  simp [cross] at hc
end Collapse

#print axioms Collapse.bipartite
end
end EntropyTransport
