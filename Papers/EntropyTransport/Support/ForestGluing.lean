import Papers.EntropyTransport.Support.ForestData

open scoped Classical

namespace ETCore.Forest
noncomputable section

variable {V : Type} [Fintype V] {X : V → Type} [∀ i, Fintype (X i)]
  {G : SimpleGraph V} {S : Finset (Edge G)} {U : Finset V} {e : Edge G} {x y : V}

omit [Fintype V] in
private theorem leaf_sets (hx : x ∉ U) (hy : y ∈ U) (he : s(x,y) = e.val) :
    U ∪ e.ends = insert x U ∧ U ∩ e.ends = {y} := by
  rw [Edge.ends_eq he]
  constructor <;> ext i <;> simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter,
    Finset.mem_singleton] <;> grind

omit [Fintype V] in
private theorem root_sets (hx : x ∉ U) : U ∪ {x} = insert x U ∧ U ∩ {x} = ∅ := by
  rw [Finset.union_comm, Finset.singleton_union]
  exact ⟨rfl, Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_right.mpr hx)⟩

theorem Order.attain (ho : Order G U S) (d : Data G X) :
    ∃ p, d.Fits U S p ∧ p.H U = d.value U S := by
  induction ho with
  | empty =>
    exact ⟨Law.independent d.node, by simp [Data.Fits], by simp [Data.value]⟩
  | @root U S x pr hx ih =>
    obtain ⟨p,hp,hent⟩ := ih
    let q := Law.independent d.node
    obtain ⟨hu,hi⟩ := root_sets hx
    have he : p.marginal (U ∩ {x}) = q.marginal (U ∩ {x}) := by
      rw [hi, Law.marginal_empty p q]
    obtain ⟨r,hr,hq,her⟩ := Law.join_bags p q he
    have hn : q.single x = d.node x := Law.independent_single _ _
    refine ⟨r, (hp.restricts pr hr).root
      ((Law.single_of_marginal hq (Finset.mem_singleton_self _)).trans hn), ?_⟩
    rw [hu, hi, Law.H_empty, hent, Data.node_entropy hn, sub_zero] at her
    rw [d.root_value hx, her]
  | @leaf U S x y e pr hx hy he hn ih =>
    obtain ⟨p,hp,hent⟩ := ih
    obtain ⟨q,hq⟩ := d.lift_edge e
    obtain ⟨hu,hi⟩ := leaf_sets hx hy he
    have hy' : y ∈ e.ends := by rw [Edge.ends_eq he]; simp
    have hs : p.marginal (U ∩ e.ends) = q.marginal (U ∩ e.ends) := by
      rw [hi]
      exact Law.marginal_of_single ((hp.1 _ hy).trans (Data.edge_node hq hy').symm)
    obtain ⟨r,hr,hrq,her⟩ := Law.join_bags p q hs
    have hz := (Law.pair_of_marginal hrq e.present.1 e.present.2).trans hq
    refine ⟨r, (hp.restricts pr hr).leaf he hz, ?_⟩
    rw [hu, hi, hent, Data.edge_entropy hq, Data.node_entropy (hp.1 _ hy)] at her
    rw [d.leaf_value hx he hn, her]

theorem Order.upper (ho : Order G U S) (d : Data G X) (p : Joint X) (hp : d.Fits U S p) :
    p.H U ≤ d.value U S := by
  induction ho with
  | empty => simp [Data.value]
  | @root U S x _ hx ih =>
    specialize ih ⟨fun i hi => hp.1 _ (Finset.mem_insert_of_mem hi), hp.2⟩
    obtain ⟨hu,hi⟩ := root_sets hx
    have h := p.H_submod U {x}
    rw [hu, hi, Law.H_empty, add_zero, Data.node_entropy (hp.1 x (Finset.mem_insert_self _ _))] at h
    rw [d.root_value hx]
    exact h.trans (add_le_add_left ih _)
  | @leaf U S x y e _ hx hy he hn ih =>
    specialize ih ⟨fun i hi => hp.1 _ (Finset.mem_insert_of_mem hi),
      fun f hf => hp.2 _ (Finset.mem_insert_of_mem hf)⟩
    obtain ⟨hu,hi⟩ := leaf_sets hx hy he
    have h := p.H_submod U e.ends
    rw [hu, hi, Data.node_entropy (hp.1 y (Finset.mem_insert_of_mem hy)),
      Data.edge_entropy (hp.2 e (Finset.mem_insert_self _ _))] at h
    rw [d.leaf_value hx he hn]
    exact le_sub_iff_add_le.mpr (h.trans (add_le_add_left ih _))

theorem local_extension (ht : G.IsAcyclic) (d : Data G X) :
    ∃ p : Joint X, (∀ i, p.single i = d.node i) ∧ (∀ e : Edge G, p.pair e.src e.dst = d.pair e) ∧
      p.entropy = (∑ i, (d.node i).entropy) - ∑ e, d.info e := by
  obtain ⟨p,hp,he⟩ := (full_order ht).attain d
  rw [p.H_univ] at he
  exact ⟨p, fun _ => hp.1 _ (Finset.mem_univ _), fun _ => hp.2 _ (Finset.mem_univ _), he⟩

end
end ETCore.Forest
