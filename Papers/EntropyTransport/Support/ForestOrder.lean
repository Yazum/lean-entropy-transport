import Papers.EntropyTransport.Support.Factors
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open scoped Classical
open SimpleGraph
namespace ETCore
noncomputable section

variable {V : Type} {G : SimpleGraph V} {x y : V} {e : Edge G}

namespace Edge

def ends (e : Edge G) : Finset V := {e.src,e.dst}

theorem present (e : Edge G) : e.src ∈ e.ends ∧ e.dst ∈ e.ends := by simp [ends]

theorem flip_cases (h : s(x,y) = e.val) :
    x = e.src ∧ y = e.dst ∨ x = e.dst ∧ y = e.src :=
  Sym2.eq_iff.mp (h.trans e.rep.symm)

theorem ends_eq (h : s(x,y) = e.val) : e.ends = {x,y} := by
  rcases flip_cases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact Finset.pair_comm _ _

theorem other (h : x ∈ e.ends) : ∃ y ∈ e.ends, s(x,y) = e.val := by
  rcases Finset.mem_insert.mp h with he | he
  · exact ⟨e.dst, e.present.2, by rw [he, e.rep]⟩
  · exact ⟨e.src, e.present.1, by rw [Finset.mem_singleton.mp he, Sym2.eq_swap, e.rep]⟩

theorem of_rep (h : s(x,y) = e.val) : G.Adj x y :=
  by change s(x,y) ∈ G.edgeSet; rw [h]; exact e.property

end Edge

namespace Forest

variable {U : Finset V} {S R : Finset (Edge G)}

def selected (S : Finset (Edge G)) : SimpleGraph V where
  Adj i j := ∃ e ∈ S, s(i,j) = e.val
  symm := by rintro i j ⟨e,he,h⟩; exact ⟨e,he,Sym2.eq_swap.trans h⟩
  loopless := ⟨by rintro i ⟨e,_,h⟩; exact (Edge.of_rep h).ne rfl⟩

theorem selected_le (S : Finset (Edge G)) : selected S ≤ G := by
  rintro i j ⟨e,_,h⟩
  exact Edge.of_rep h

theorem selected_mono (h : R ⊆ S) : selected R ≤ selected S := by
  rintro i j ⟨e,he,hm⟩
  exact ⟨e,h he,hm⟩

theorem mem_selected (e : Edge G) : (selected S).Adj e.src e.dst ↔ e ∈ S := by
  constructor
  · rintro ⟨d,hd,h⟩
    exact (show d = e from Subtype.ext (h.symm.trans e.rep)) ▸ hd
  · exact fun h => ⟨e,h,e.rep⟩

@[simp] theorem selected_empty (G : SimpleGraph V) :
    selected (∅ : Finset (Edge G)) = ⊥ := by
  ext
  simp [selected]

@[simp] theorem selected_all [Fintype V] (G : SimpleGraph V) :
    selected (Finset.univ : Finset (Edge G)) = G := by
  refine le_antisymm (selected_le _) ?_
  intro i j h
  exact ⟨⟨s(i,j), h⟩, Finset.mem_univ _, rfl⟩

inductive Order (G : SimpleGraph V) : Finset V → Finset (Edge G) → Prop
  | empty : Order G ∅ ∅
  | root {U : Finset V} {S : Finset (Edge G)} {x : V} (prev : Order G U S)
      (new : x ∉ U) : Order G (insert x U) S
  | leaf {U : Finset V} {S : Finset (Edge G)} {x y : V} {e : Edge G} (prev : Order G U S)
      (new : x ∉ U) (old : y ∈ U) (rep : s(x,y) = e.val) (fresh : e ∉ S) :
      Order G (insert x U) (insert e S)

theorem Order.inside (h : Order G U S) : ∀ e ∈ S, e.ends ⊆ U := by
  induction h with
  | empty => simp
  | root _ _ ih => exact fun e he => (ih e he).trans (Finset.subset_insert _ _)
  | @leaf U S x y e _ _ hy he _ ih =>
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · rw [Edge.ends_eq he]
      exact Finset.insert_subset (Finset.mem_insert_self _ _)
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hy))
    · exact (ih d hd).trans (Finset.subset_insert _ _)

private theorem low_degree {I : Type} [Fintype I] [Nonempty I] {T : SimpleGraph I}
    (ht : T.IsAcyclic) : ∃ i, (T.neighborSet i).Subsingleton := by
  rcases subsingleton_or_nontrivial I with hi | hi
  · exact ⟨Classical.arbitrary _, fun _ _ _ _ => hi.elim _ _⟩
  obtain ⟨H, h₁, _, hH⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic
    (show T ≤ ⊤ from le_top) ht
  obtain ⟨i, he⟩ := hH.exists_vert_degree_one_of_nontrivial
  obtain ⟨_, _, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp he
  exact ⟨i, fun j hj k hk => (hu j (h₁ hj)).trans (hu k (h₁ hk)).symm⟩

private theorem last_vertex (h : (selected S).IsAcyclic) (hu : U.Nonempty)
    (hs : ∀ e ∈ S, e.ends ⊆ U) :
    ∃ x ∈ U, ∀ e ∈ S, x ∈ e.ends → ∀ d ∈ S, x ∈ d.ends → e = d := by
  letI : Nonempty ↥U := hu.to_subtype
  obtain ⟨x,hx⟩ := low_degree (h.induce (U : Set V))
  refine ⟨x.val, x.property, fun e he hxe d hd hxd => ?_⟩
  obtain ⟨y,hy,ey⟩ := Edge.other hxe
  obtain ⟨z,hz,ez⟩ := Edge.other hxd
  have hyz := hx (x := ⟨y, hs _ he hy⟩) (y := ⟨z, hs _ hd hz⟩)
    (show (selected S).Adj x.val y from ⟨e,he,ey⟩)
    (show (selected S).Adj x.val z from ⟨d,hd,ez⟩)
  obtain rfl : y = z := congrArg Subtype.val hyz
  exact Subtype.ext (ey.symm.trans ez)

theorem order_of_acyclic (h : (selected S).IsAcyclic) (hs : ∀ e ∈ S, e.ends ⊆ U) :
    Order G U S := by
  induction U using Finset.strongInductionOn generalizing S with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hu
    · have he : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he =>
        Finset.notMem_empty _ (hs _ he e.present.1)
      rw [he]
      exact .empty
    obtain ⟨x,hx,hl⟩ := last_vertex h hu hs
    by_cases hac : ∃ e ∈ S, x ∈ e.ends
    · obtain ⟨e,he,hxe⟩ := hac
      obtain ⟨y,hy,heq⟩ := Edge.other hxe
      have hyu := Finset.mem_erase.mpr ⟨(Edge.of_rep heq).ne.symm, hs e he hy⟩
      have hstep := ih _ (Finset.erase_ssubset hx)
        (h.anti (selected_mono (Finset.erase_subset e S))) (by
          intro d hd i hi
          obtain ⟨hne, hd⟩ := Finset.mem_erase.mp hd
          exact Finset.mem_erase.mpr ⟨fun eq => hne (hl _ hd (eq ▸ hi) _ he hxe), hs d hd hi⟩)
      have hr := hstep.leaf (Finset.notMem_erase _ _) hyu heq (Finset.notMem_erase _ _)
      rwa [Finset.insert_erase hx, Finset.insert_erase he] at hr
    · have hstep := ih _ (Finset.erase_ssubset hx) h (fun d hd i hi =>
        Finset.mem_erase.mpr ⟨fun eq => hac ⟨d, hd, eq ▸ hi⟩, hs d hd hi⟩)
      have hr := hstep.root (Finset.notMem_erase _ _)
      rwa [Finset.insert_erase hx] at hr

theorem spanning_order [Fintype V] (h : (selected S).IsAcyclic) :
    Order G Finset.univ S := order_of_acyclic h (fun _ _ => Finset.subset_univ _)

theorem full_order [Fintype V] (h : G.IsAcyclic) : Order G Finset.univ Finset.univ :=
  spanning_order (by rwa [selected_all])

end Forest
end
end ETCore
