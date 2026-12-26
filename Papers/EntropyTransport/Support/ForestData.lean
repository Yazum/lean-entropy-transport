import Papers.EntropyTransport.Support.ForestMarginals

open scoped Classical
namespace ETCore.Forest
noncomputable section

variable {V : Type} {X : V → Type} [∀ i, Fintype (X i)] {G : SimpleGraph V}

structure Data (G : SimpleGraph V) (X : V → Type) [∀ i, Fintype (X i)] where
  node : ∀ i, Law (X i)
  pair : ∀ e : Edge G, Law (X e.src × X e.dst)
  left : ∀ e, (pair e).push Prod.fst = node e.src
  right : ∀ e, (pair e).push Prod.snd = node e.dst

namespace Data

variable {U A : Finset V} {S : Finset (Edge G)} {e : Edge G} {x y : V}

def info (d : Data G X) (e : Edge G) : ℝ :=
  (d.node e.src).entropy + (d.node e.dst).entropy - (d.pair e).entropy

def value (d : Data G X) (U : Finset V) (S : Finset (Edge G)) : ℝ :=
  (∑ i ∈ U, (d.node i).entropy) - ∑ e ∈ S, d.info e

theorem root_value (d : Data G X) (hx : x ∉ U) :
    d.value (insert x U) S = d.value U S + (d.node x).entropy := by
  rw [value, value, Finset.sum_insert hx]
  ring

theorem leaf_value (d : Data G X) (hx : x ∉ U) (he : s(x,y) = e.val) (hn : e ∉ S) :
    d.value (insert x U) (insert e S) = d.value U S + (d.pair e).entropy - (d.node y).entropy := by
  rw [value, value, Finset.sum_insert hx, Finset.sum_insert hn, info]
  rcases Edge.flip_cases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> ring

variable [Fintype V] {p q : Joint X} {d : Data G X}

def ofLaw (G : SimpleGraph V) (p : Joint X) : Data G X where
  node := p.single
  pair e := p.pair e.src e.dst
  left _ := Law.pair_fst _ _ _
  right _ := Law.pair_snd _ _ _

def Fits (d : Data G X) (U : Finset V) (S : Finset (Edge G)) (p : Joint X) : Prop :=
  (∀ i ∈ U, p.single i = d.node i) ∧ ∀ e ∈ S, p.pair e.src e.dst = d.pair e

theorem Fits.restricts (h : d.Fits U S p) (ho : Order G U S) (he : q.marginal U = p.marginal U) :
    d.Fits U S q :=
  ⟨fun i hi => (Law.single_of_marginal he hi).trans (h.1 i hi),
    fun e hm => (Law.pair_of_marginal he (ho.inside _ hm e.present.1)
      (ho.inside _ hm e.present.2)).trans (h.2 e hm)⟩

theorem Fits.root (h : d.Fits U S p) (hx : p.single x = d.node x) :
    d.Fits (insert x U) S p :=
  ⟨by rw [Finset.forall_mem_insert]; exact ⟨hx, h.1⟩, h.2⟩

theorem edge_node (h : p.pair e.src e.dst = d.pair e) (hx : x ∈ e.ends) :
    p.single x = d.node x := by
  rcases Finset.mem_insert.mp hx with hx | hx
  · rw [hx, ← p.pair_fst e.src e.dst, h, d.left]
  · rw [Finset.mem_singleton.mp hx, ← p.pair_snd e.src e.dst, h, d.right]

theorem Fits.leaf (h : d.Fits U S p) (he : s(x,y) = e.val)
    (hp : p.pair e.src e.dst = d.pair e) : d.Fits (insert x U) (insert e S) p :=
  ⟨(h.root (edge_node hp (by rw [Edge.ends_eq he]; simp : x ∈ e.ends))).1,
    by rw [Finset.forall_mem_insert]; exact ⟨hp,h.2⟩⟩

theorem lift_edge (d : Data G X) (e : Edge G) :
    ∃ p : Joint X, p.pair e.src e.dst = d.pair e := by
  obtain ⟨x₀, _⟩ := (Law.independent d.node).exists_pos
  let f := fun z : X e.src × X e.dst => Function.update
    (Function.update x₀ e.src z.1) e.dst z.2
  have hf : (fun x : ∀ i, X i => (x e.src,x e.dst)) ∘ f = id := by
    funext z
    simp [f, e.adj.ne]
  exact ⟨(d.pair e).push f, by rw [Law.pair, Law.push_push, hf, Law.push_id]⟩

theorem edge_entropy (h : p.pair e.src e.dst = d.pair e) :
    p.H e.ends = (d.pair e).entropy := by
  rw [Edge.ends, Law.H_pair, h]

theorem node_entropy (h : p.single x = d.node x) : p.H {x} = (d.node x).entropy := by
  rw [Scopes.H_single, h]

end Data
end
end ETCore.Forest
