import Papers.EntropyTransport.Support.ForestGluing

open scoped Classical
namespace ETCore.Forest
noncomputable section

variable {U V : Type} [Fintype U] [Fintype V]
    {X : V → Type} [∀ i, Fintype (X i)] {T : SimpleGraph U} {G : SimpleGraph V}
    {β : EdgeTables G X} {p q : Joint X} {μ : ∀ i, Law (X i)}

theorem tables_eq (h : ∀ e : Edge G, p.pair e.src e.dst = q.pair e.src e.dst) :
    p.tables G = q.tables G := by
  funext i j hij
  let e : Edge G := ⟨s(i,j),hij⟩
  have hm := Law.marginal_of_pair (h e)
  change p.marginal e.ends = q.marginal e.ends at hm
  rw [Edge.ends_eq (show s(i,j) = e.val from rfl)] at hm
  exact Law.pair_of_marginal hm (by simp) (by simp)

theorem maximum (ht : G.IsAcyclic) (hg : ∀ i, ∃ j, G.Adj i j) (hp : p ∈ β.extensions) :
    β.maxEntropy = (∑ i, (p.single i).entropy) - ∑ e : Edge G, p.info e := by
  obtain ⟨r,hr,he,_⟩ := EdgeTables.Compatible.entropy_attained (β := β) ⟨p,hp⟩
  obtain ⟨q,_,hq,hqe⟩ := local_extension ht (Data.ofLaw G p)
  have hmem : q ∈ β.extensions := (tables_eq (q := p) hq).trans hp
  apply le_antisymm
  · have hfit : (Data.ofLaw G p).Fits Finset.univ Finset.univ r :=
      ⟨fun i _ => EdgeTables.single_eq hr hp hg i, fun e _ =>
        (EdgeTables.mem_extensions.mp hr _ _ e.adj).trans
          (EdgeTables.mem_extensions.mp hp _ _ e.adj).symm⟩
    have h := (full_order ht).upper _ r hfit
    rw [Law.H_univ, he] at h
    exact h
  · exact hqe.symm.le.trans (EdgeTables.entropy_le hmem)

end
end ETCore.Forest
