import Papers.EntropyTransport.Rectangular
import Papers.EntropyTransport.ImageEdge
import Papers.EntropyTransport.WeakForward

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore ETBase MeasureTheory
namespace Collapse
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- A single distribution, obtained by choosing an edge uniformly and
collapsing with the orientation fixed by the two parts. -/
theorem straight_certificate (hw : WeaklyNorming G) (hc : G.Connected) (e : Edge G)
    (S : Sides G) [Nonempty (Edge G)] :
    Certificate ((Law.uniform (Edge G)).push S.straight) 1 := by
  have hG := covered hc e
  apply (partitionTransport_iff_certificate hG hG).mp
  intro X _ μ A ha
  rw [one_mul,Law.expect_push]
  have ht := rectangular hw hc e S ha μ
  rw [Finset.mul_sum] at ht
  exact ht

theorem weakly_norming_iff (hc : G.Connected) (e : Edge G) :
    WeaklyNorming G ↔ ∃ w : Law (G →g G), Certificate w 1 ∧
      ∃ φ : G →g G, 0 < w.val φ ∧ ∃ b : Edge G, Set.range φ = {b.src,b.dst} := by
  constructor
  · intro hw
    haveI : Nonempty (Edge G) := ⟨e⟩
    obtain ⟨S⟩ := bipartite hw e
    refine ⟨_,straight_certificate hw hc e S,S.straight e,?_,Edge.image (S.straight e) e,range_of_good hc e ?_⟩
    · exact ((Law.uniform (Edge G)).push_apply_pos_iff S.straight _).mpr
        ⟨e,rfl,uniformFiniteWeight_pos e⟩
    · exact fun a b => (S.straight_image e a).trans (S.straight_image e b).symm
  · rintro ⟨w,hw,φ,hφ,b,hb⟩
    exact weak_of_collapse (covered hc e) e hw hφ (good_of_range b hb) volume
end Collapse

#print axioms Collapse.straight_certificate
#print axioms Collapse.weakly_norming_iff
end
end EntropyTransport
