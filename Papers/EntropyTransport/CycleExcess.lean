import Papers.EntropyTransport.ShortestCycle

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore ETCore.Forest SimpleGraph
namespace Switch

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem cyclic_excess {T : Finset (ETCore.Edge G)} (hn : ¬(selected T).IsAcyclic) :
    Fintype.card V < T.card + cc T := by
  obtain ⟨H,hle,ha,hr⟩ := (selected T).exists_isAcyclic_reachable_eq_le
  let B := T.filter (fun e => H.Adj e.src e.dst)
  have he : selected B = H := by
    refine le_antisymm ?_ ?_
    · rintro i j ⟨e,hb,hij⟩
      have he := (Finset.mem_filter.mp hb).2
      rcases ETCore.Edge.flip_cases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact he
      · exact he.symm
    · intro i j hij
      obtain ⟨e,ht,hij'⟩ := hle hij
      refine ⟨e,Finset.mem_filter.mpr ⟨ht,?_⟩,hij'⟩
      change s(e.src,e.dst) ∈ H.edgeSet
      rw [e.rep,← hij']
      exact hij
  have heq : cc B = cc T := by
    unfold cc
    rw [he]
    unfold SimpleGraph.ConnectedComponent
    rw [hr]
  have hcnt := card_add_cc (S := B) (by rwa [he])
  rw [heq] at hcnt
  have hb : B ⊆ T := Finset.filter_subset _ _
  have hlt := Finset.card_lt_card (show B ⊂ T from
    ⟨hb,fun h => hn (by rw [← Finset.Subset.antisymm hb h,he]; exact ha)⟩)
  omega

theorem erase_forest {C : Finset V} (hc : C.card = G.girth)
    {e : ETCore.Edge G} (he : e ∈ active G (marked C)) :
    (selected ((active G (marked C)).erase e)).IsAcyclic := by
  intro v p hp
  have sub := tail_subset (Finset.erase_subset e (active G (marked C))) p
  have hm := hp.mapLe (selected_le _)
  have hl := girth_le_length hm
  rw [map_length] at hl
  have hu := Finset.card_le_card sub
  rw [cycle_size hp] at hu
  have hC := Finset.eq_of_subset_of_card_le sub (by rw [cycle_size hp]; omega)
  have hv (i : V) (hi : marked C i = true) : i ∈ (p.mapLe (selected_le _)).support := by
    rw [Walk.support_mapLe_eq_support]
    have hi' : i ∈ C := by simpa [marked] using hi
    rw [← hC,List.mem_toFinset] at hi'
    exact List.mem_of_mem_tail hi'
  have hs := (mem_filter.mp he).2
  have hx := no_chord hm (by rw [map_length]; exact hu.trans_eq hc) (hv _ hs.1) (hv _ hs.2) e.adj
  rw [Walk.edges_mapLe_eq_edges] at hx
  exact Finset.notMem_erase _ _ ((mem_selected e).mp (p.adj_of_mem_edges hx))

theorem shortest_set (hn : ¬ G.IsAcyclic) :
    ∃ C : Finset V, C.card = G.girth ∧ 3 ≤ C.card ∧
      (active G (marked C)).card + cc (active G (marked C)) = Fintype.card V + 1 := by
  obtain ⟨x,p,hp,hl⟩ := SimpleGraph.exists_girth_eq_length.mpr hn
  let C := p.support.tail.toFinset
  have hC : C.card = G.girth := (cycle_size hp).trans hl.symm
  refine ⟨C,hC,by rw [hC,hl]; exact hp.three_le_length,?_⟩
  have hv (i : V) (hi : i ∈ p.support) : marked C i = true := by
    simp only [marked,C,decide_eq_true_eq,List.mem_toFinset]
    rcases p.mem_support_iff.mp hi with rfl|h
    · exact p.end_mem_tail_support hp.not_nil
    · exact h
  let T := active G (marked C)
  have h : ∀ e ∈ p.edges, e ∈ (selected T).edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ i j =>
      exact active_adj.mpr ⟨p.adj_of_mem_edges he, hv _ (p.fst_mem_support_of_mem_edges he),
        hv _ (p.snd_mem_support_of_mem_edges he)⟩
  have hcy : ¬ (selected T).IsAcyclic := fun ha => ha _ (hp.transfer h)
  have hlo := cyclic_excess hcy
  have hne : T.Nonempty := by
    by_contra! hz
    apply hcy
    rw [hz,selected_empty]
    exact isAcyclic_bot
  obtain ⟨e,he⟩ := hne
  have hh := card_add_cc (erase_forest hC he)
  rw [Finset.card_erase_of_mem he] at hh
  have hm : cc T ≤ cc (T.erase e) :=
    ConnectedComponent.card_le_card_of_le (selected_mono (erase_subset e T))
  change T.card + cc T = _
  change T.card - 1 + cc (T.erase e) = _ at hh
  omega
end Switch

#print axioms Switch.cyclic_excess
#print axioms Switch.erase_forest
#print axioms Switch.shortest_set
end
end EntropyTransport
