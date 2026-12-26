import Papers.EntropyTransport.Orientation

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore
namespace Collapse
variable {V : Type} {G : SimpleGraph V} {φ : G →g G}

theorem range_of_good (hc : G.Connected) (e : Edge G) (h : Good φ) :
    Set.range φ = { (Edge.image φ e).src, (Edge.image φ e).dst } := by
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨j,hij⟩ := covered hc e i
    have hx : s(φ i,φ j) = (Edge.image φ e).val :=
      congrArg Subtype.val (h ⟨s(i,j),hij⟩ e)
    rcases ETCore.Edge.flip_cases hx with ⟨h₁,_⟩ | ⟨h₂,_⟩
    · exact Or.inl h₁
    · exact Or.inr h₂
  · intro hv
    rcases ETCore.Edge.flip_cases (Edge.image_rep φ e) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rcases hv with rfl|hv
      · exact ⟨_,h₁⟩
      · exact ⟨_,h₂.trans (Eq.symm hv)⟩
    · rcases hv with rfl|hv
      · exact ⟨_,h₂⟩
      · exact ⟨_,h₁.trans (Eq.symm hv)⟩

theorem good_of_range (b : Edge G) (h : Set.range φ = {b.src, b.dst}) : Good φ := by
  have hm (x : V) : φ x = b.src ∨ φ x = b.dst := by
    have hx : φ x ∈ Set.range φ := ⟨x,rfl⟩
    rw [h] at hx
    exact hx
  have ht (a : Edge G) : Edge.image φ a = b := by
    apply Subtype.ext
    rw [← Edge.image_rep, ← b.rep]
    have ne := (φ.map_adj a.adj).ne
    rcases hm a.src with hs|hs <;> rcases hm a.dst with hd|hd
    · exact (ne (hs.trans hd.symm)).elim
    · rw [hs,hd]
    · rw [hs,hd,Sym2.eq_swap]
    · exact (ne (hs.trans hd.symm)).elim
  exact fun a d => (ht a).trans (ht d).symm
end Collapse

#print axioms Collapse.range_of_good
#print axioms Collapse.good_of_range
end
end EntropyTransport
