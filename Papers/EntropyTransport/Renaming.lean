import Papers.EntropyTransport.Support.Replacement

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore
namespace Assembly

/-- Both edges and vertices are renamed, with every edge factor accounted for. -/
structure Renaming (N M : Network) where
  vert : N.V ≃ M.V
  label : N.L ≃ M.L
  compat : ∀ a, M.ends (label a) = (N.ends a).map vert

variable {N M : Network}

theorem adj_iff (N : Network) (x y : N.V) :
    N.graph.Adj x y ↔ ∃ a, N.ends a = s(x,y) := by
  change s(x,y) ∈ N.graph.edgeSet ↔ _
  constructor
  · rw [Network.graph,SimpleGraph.edgeSet_fromEdgeSet]
    exact fun h => h.1
  · rintro ⟨a,ha⟩
    rw [← ha]
    exact N.mem_graph a

namespace Renaming
variable (r : Renaming N M)

theorem injective : Function.Injective (Sym2.map r.vert) := by
  have hl : Function.LeftInverse (Sym2.map r.vert.symm) (Sym2.map r.vert) := by
    intro x
    rw [Sym2.map_map,show r.vert.symm ∘ r.vert = id from funext r.vert.symm_apply_apply]
    exact congrFun Sym2.map_id x
  exact hl.injective

def iso (r : Renaming N M) : N.graph ≃g M.graph where
  toEquiv := r.vert
  map_rel_iff' := by
    intro x y
    rw [adj_iff,adj_iff]
    constructor
    · rintro ⟨l,hl⟩
      obtain ⟨b,rfl⟩ := r.label.surjective l
      exact ⟨b,r.injective ((r.compat b).symm.trans hl)⟩
    · rintro ⟨b,hb⟩
      exact ⟨r.label b,(r.compat b).trans (congrArg (Sym2.map r.vert) hb)⟩

include r in
theorem simple (h : Function.Injective M.ends) : Function.Injective N.ends := by
  intro a b hab
  apply r.label.injective
  apply h
  rw [r.compat,r.compat,hab]
end Renaming
end Assembly

#print axioms Assembly.Renaming.iso
#print axioms Assembly.Renaming.simple
end
end EntropyTransport
