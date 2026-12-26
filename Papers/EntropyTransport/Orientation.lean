import Papers.EntropyTransport.Bipartite
import Papers.EntropyTransport.Support.ForestOrder

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore
namespace Collapse
variable {V : Type} {G : SimpleGraph V}

theorem covered (hc : G.Connected) (e : Edge G) (i : V) : ∃ j, G.Adj i j := by
  by_cases h : i = e.src
  · exact ⟨e.dst,h ▸ e.adj⟩
  obtain ⟨p⟩ := hc.preconnected i e.src
  generalize hu : e.src = u at p h
  cases p with
  | nil => exact (h rfl).elim
  | cons ha _ => exact ⟨_,ha⟩

namespace Sides
variable (S : Sides G)

def pick (b : Edge G) (c : Bool) : V := if c = S.side b.src then b.src else b.dst

theorem pick_src (b : Edge G) : S.pick b (S.side b.src) = b.src := if_pos rfl

theorem pick_dst (b : Edge G) : S.pick b (S.side b.dst) = b.dst :=
  if_neg (S.diff b.adj.symm)

theorem side_pick (b : Edge G) (c : Bool) : S.side (S.pick b c) = c := by
  have hn := S.diff b.adj
  unfold pick
  split
  · exact Eq.symm ‹_›
  · revert hn
    generalize S.side b.src = s, S.side b.dst = t at *
    cases c <;> cases s <;> cases t <;> simp_all

theorem pick_pair (b : Edge G) {c d : Bool} (h : c ≠ d) :
    s(S.pick b c,S.pick b d) = b.val := by
  rw [← b.rep]
  by_cases hc : c = S.side b.src
  · rw [pick,pick,if_pos hc,if_neg (show d ≠ S.side b.src from hc ▸ Ne.symm h)]
  · have hd : d = S.side b.src := by
      revert hc
      generalize S.side b.src = t
      cases t <;> cases c <;> cases d <;> simp_all
    rw [pick,pick,if_neg hc,if_pos hd,Sym2.eq_swap]

def straight (b : Edge G) : G →g G where
  toFun i := S.pick b (S.side i)
  map_rel' h := ETCore.Edge.of_rep (S.pick_pair b (S.diff h))

def flipped (b : Edge G) : G →g G where
  toFun i := S.pick b (!(S.side i))
  map_rel' h := ETCore.Edge.of_rep (S.pick_pair b (by simpa using S.diff h))

theorem straight_image (b e : Edge G) : Edge.image (S.straight b) e = b :=
  Subtype.ext ((Edge.image_rep (S.straight b) e).symm.trans (S.pick_pair b (S.diff e.adj)))

theorem flipped_image (b e : Edge G) : Edge.image (S.flipped b) e = b :=
  Subtype.ext ((Edge.image_rep (S.flipped b) e).symm.trans (S.pick_pair b (by
    simpa [flipped] using S.diff e.adj)))

theorem flip_straight (b e : Edge G) : (S.flipped b).comp (S.straight e) = S.flipped b := by
  ext x
  change S.pick b (!(S.side (S.pick e (S.side x)))) = _
  rw [side_pick]
  rfl

theorem flip_flipped (b e : Edge G) : (S.flipped b).comp (S.flipped e) = S.straight b := by
  ext x
  change S.pick b (!(S.side (S.pick e (!(S.side x))))) = _
  rw [side_pick,Bool.not_not]
  rfl

private theorem bool_same {a b c d : Bool} (h : a ≠ b) (k : c ≠ d) : c = a ↔ d = b := by
  revert h k
  cases a <;> cases b <;> cases c <;> cases d <;> simp

theorem agrees_on_walk (φ : G →g G) {x y : V} (p : G.Walk x y) :
    S.side (φ x) = S.side x ↔ S.side (φ y) = S.side y := by
  induction p with
  | nil => rfl
  | cons h _ ih =>
    refine Iff.trans ?_ ih
    have h₁ := S.diff h
    have h₂ := S.diff (φ.map_adj h)
    exact bool_same h₁ h₂

theorem dichotomy (hc : G.Connected) (b : Edge G) {φ : G →g G}
    (h : ∀ e : Edge G, Edge.image φ e = b) :
    φ = S.straight b ∨ φ = S.flipped b := by
  have he (i : V) : φ i = S.pick b (S.side (φ i)) := by
    obtain ⟨j,hij⟩ := covered hc b i
    let e : Edge G := ⟨s(i,j),hij⟩
    have hx : s(φ i, φ j) = b.val := congrArg Subtype.val (h e)
    rcases ETCore.Edge.flip_cases hx with ⟨hh,_⟩|⟨hh,_⟩
    · rw [hh,pick_src]
    · rw [hh,pick_dst]
  have ht (i : V) : S.side (φ b.src) = S.side b.src ↔ S.side (φ i) = S.side i :=
    S.agrees_on_walk φ (hc.preconnected b.src i).some
  by_cases hx : S.side (φ b.src) = S.side b.src
  · left
    ext i
    exact (he i).trans (congrArg (S.pick b) ((ht i).mp hx))
  · right
    ext i
    have hn := mt (ht i).mpr hx
    have hd : S.side (φ i) = !(S.side i) := by
      revert hn
      generalize S.side (φ i) = a, S.side i = c
      cases a <;> cases c <;> simp
    exact (he i).trans (congrArg (S.pick b) hd)
end Sides
end Collapse

#print axioms Collapse.Sides.dichotomy
#print axioms Collapse.Sides.flip_flipped
end
end EntropyTransport
