import Papers.EntropyTransport.ActiveGraph
import Mathlib.Combinatorics.SimpleGraph.Girth

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore ETCore.Forest SimpleGraph
namespace Switch
variable {V : Type} {G : SimpleGraph V}

theorem start_chord {x y : V} {p : G.Walk x x} (hc : p.IsCycle)
    (hl : p.length ≤ G.girth) (hy : y ∈ p.support) (h : G.Adj x y) : s(x,y) ∈ p.edges := by
  by_contra hn
  have hp : (p.dropUntil y hy).IsPath := by
    have ha : ((p.takeUntil y hy).append (p.dropUntil y hy)).IsCycle := by rwa [p.take_spec hy]
    exact ha.isPath_of_append_right (Walk.not_nil_of_ne h.ne)
  have h₁ := girth_le_length ((Walk.cons_isCycle_iff _ h.symm).mpr
    ⟨hc.isPath_takeUntil hy, fun he => hn (by rw [Sym2.eq_swap]; exact p.edges_takeUntil_subset hy he)⟩)
  have h₂ := girth_le_length ((Walk.cons_isCycle_iff _ h).mpr
    ⟨hp, fun he => hn (p.edges_dropUntil_subset hy he)⟩)
  rw [Walk.length_cons] at h₁ h₂
  have he := congrArg Walk.length (p.take_spec hy)
  rw [Walk.length_append] at he
  have := hc.three_le_length
  omega

theorem no_chord {v x y : V} {p : G.Walk v v} (hc : p.IsCycle)
    (hl : p.length ≤ G.girth) (hx : x ∈ p.support) (hy : y ∈ p.support) (h : G.Adj x y) :
    s(x,y) ∈ p.edges :=
  (p.rotate_edges x hx).perm.mem_iff.mp (start_chord (hc.rotate hx)
    (by simpa using hl) ((p.mem_support_rotate_iff x hx).mpr hy) h)

theorem map_length {H : SimpleGraph V} (h : G ≤ H) {x y : V} (p : G.Walk x y) :
    (p.mapLe h).length = p.length := by
  have he := congrArg List.length (Walk.support_mapLe_eq_support h p)
  rw [Walk.length_support,Walk.length_support] at he
  omega

variable [Fintype V]
def marked (S : Finset V) : V → Bool := fun i => decide (i ∈ S)

theorem tail_subset {T : Finset (ETCore.Edge G)} {S : Finset V} {x y : V}
    (hs : T ⊆ active G (marked S)) (p : (selected T).Walk x y) :
    p.support.tail.toFinset ⊆ S := by
  intro z hz
  rw [List.mem_toFinset] at hz
  induction p with
  | nil => simp at hz
  | cons ha p ih =>
    change z ∈ p.support at hz
    rcases p.mem_support_iff.mp hz with rfl|hz
    · have h := (active_adj.mp (selected_mono hs ha)).2.2
      simpa [marked] using h
    · exact ih hz

omit [Fintype V] in
theorem cycle_size {v : V} {p : G.Walk v v} (hc : p.IsCycle) :
    p.support.tail.toFinset.card = p.length := by
  rw [List.toFinset_card_of_nodup hc.support_nodup,List.length_tail,p.length_support]
  omega

theorem small_forest {S : Finset V} (h : S.card < G.girth) :
    (selected (active G (marked S))).IsAcyclic := by
  intro v p hc
  have hu := Finset.card_le_card (tail_subset (Finset.Subset.refl _) p)
  rw [cycle_size hc] at hu
  have hl := girth_le_length (hc.mapLe (selected_le _))
  rw [map_length] at hl
  omega
end Switch

#print axioms Switch.no_chord
#print axioms Switch.small_forest
end
end EntropyTransport
