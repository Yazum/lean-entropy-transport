import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Option

open scoped Classical

namespace ETCore
noncomputable section

variable {V T : Type} {G : SimpleGraph V} {H : SimpleGraph T}

def vertexRel (G : SimpleGraph V) : Setoid V where
  r x y := ∃ f : G ≃g G, f x = y
  iseqv := by
    constructor
    · exact fun _ => ⟨RelIso.refl _, rfl⟩
    · rintro x _ ⟨f, rfl⟩
      exact ⟨f.symm, f.symm_apply_apply _⟩
    · rintro x _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
      exact ⟨f.trans g, rfl⟩

def edgeRel (G : SimpleGraph V) : Setoid G.edgeSet where
  r e d := ∃ f : G ≃g G, f.mapEdgeSet e = d
  iseqv := by
    constructor
    · intro e
      refine ⟨RelIso.refl _, Subtype.ext ?_⟩
      exact congrFun Sym2.map_id e.val
    · rintro e _ ⟨f, rfl⟩
      exact ⟨f.symm, f.mapEdgeSet.symm_apply_apply _⟩
    · rintro e _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
      exact ⟨f.trans g, Subtype.ext (Sym2.map_map (f := f) (g := g) e.val).symm⟩

abbrev VertexOrbits (G : SimpleGraph V) := Quotient (vertexRel G)
abbrev EdgeOrbits (G : SimpleGraph V) := Quotient (edgeRel G)

def vertexOrbitCount (G : SimpleGraph V) := Nat.card (VertexOrbits G)
def edgeOrbitCount (G : SimpleGraph V) := Nat.card (EdgeOrbits G)

theorem vertex_orbits_le [Fintype V] (s : V → T) (r : T)
    (hl : ∀ f : G ≃g G, ∀ x, (vertexRel H).r (s x) (s (f x)))
    (hc : ∀ y, (vertexRel H).r r y ∨ ∃ x, (vertexRel H).r (s x) y) :
    vertexOrbitCount H ≤ vertexOrbitCount G + 1 := by
  let Q : VertexOrbits G → VertexOrbits H := Quotient.map s (by
    rintro x _ ⟨f, rfl⟩
    exact hl f x)
  let q : Option (VertexOrbits G) → VertexOrbits H :=
    fun o => o.elim (Quotient.mk _ r) Q
  have hq : Function.Surjective q := by
    intro z
    induction z using Quotient.inductionOn with
    | _ y =>
      rcases hc y with h | ⟨x, h⟩
      · exact ⟨none, Quotient.sound h⟩
      · exact ⟨some (Quotient.mk _ x), Quotient.sound h⟩
  letI := Fintype.ofFinite (VertexOrbits G)
  have he := Nat.card_le_card_of_surjective q hq
  have ho : Nat.card (Option (VertexOrbits G)) = vertexOrbitCount G + 1 := by
    unfold vertexOrbitCount
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]
  exact he.trans_eq ho

theorem edge_orbits_le [Fintype V] (s : G.edgeSet → H.edgeSet)
    (hl : ∀ f : G ≃g G, ∀ e, (edgeRel H).r (s e) (s (f.mapEdgeSet e)))
    (hc : ∀ d, ∃ e, (edgeRel H).r (s e) d) :
    edgeOrbitCount H ≤ edgeOrbitCount G := by
  let q : EdgeOrbits G → EdgeOrbits H := Quotient.map s (by
    rintro e _ ⟨f, rfl⟩
    exact hl f e)
  apply Nat.card_le_card_of_surjective q
  intro z
  induction z using Quotient.inductionOn with
  | _ d =>
    obtain ⟨e, he⟩ := hc d
    exact ⟨Quotient.mk _ e, Quotient.sound he⟩

end
end ETCore
