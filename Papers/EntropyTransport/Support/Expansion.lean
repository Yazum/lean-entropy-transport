import Papers.EntropyTransport.Support.Connector

open scoped Classical
open ETKernel

namespace ETCore.Pieces
noncomputable section

variable {V T : Type} {G : SimpleGraph V} {X : V → Type} (P : Pieces G X)

abbrev connector (e : Edge G) := P.link e.src e.dst e.adj

abbrev Inner (e : Edge G) := (P.connector e).Inner

abbrev Vertices := (Σ i, X i) ⊕ (Σ e : Edge G, P.Inner e)

abbrev Owners :=
  (Σ i, Edge (P.piece i)) ⊕ (Σ e : Edge G, Edge (P.connector e).graph)

def insertSite (i : V) : X i ↪ P.Vertices :=
  (Function.Embedding.sigmaMk i).trans Function.Embedding.inl

def endpoints (e : Edge G) : (X e.src ⊕ X e.dst) ↪ (Σ i, X i) where
  toFun := Sum.elim (Sigma.mk e.src) (Sigma.mk e.dst)
  inj' := by
    rintro (a | b) (c | d) h
    · exact congrArg Sum.inl (sigma_mk_injective h)
    · exact (e.adj.ne (Sigma.mk.inj h).1).elim
    · exact (e.adj.ne.symm (Sigma.mk.inj h).1).elim
    · exact congrArg Sum.inr (sigma_mk_injective h)

def insertLink (e : Edge G) : (P.connector e).V ↪ P.Vertices :=
  (P.connector e).place.trans ((endpoints (X := X) e).sumMap (Function.Embedding.sigmaMk (β := P.Inner) e))

def ends : P.Owners → Sym2 P.Vertices
  | Sum.inl ⟨i, a⟩ => a.val.map (P.insertSite i)
  | Sum.inr ⟨e, a⟩ => a.val.map (P.insertLink e)

theorem loopless (a : P.Owners) : ¬(P.ends a).IsDiag := by
  rcases a with ⟨i, a⟩ | ⟨e, a⟩
  · exact fun h => (P.piece i).not_isDiag_of_mem_edgeSet a.property
      ((Sym2.isDiag_map (P.insertSite i).injective).mp h)
  · exact fun h => (P.connector e).graph.not_isDiag_of_mem_edgeSet a.property
      ((Sym2.isDiag_map (P.insertLink e).injective).mp h)

def assemble (x : ∀ i, X i → T) (z : ∀ e, P.Inner e → T) : P.Vertices → T :=
  Sum.elim (Sigma.uncurry x) (Sigma.uncurry z)

theorem read_link (x : ∀ i, X i → T) (z : ∀ e, P.Inner e → T) (e : Edge G) :
    P.assemble x z ∘ P.insertLink e =
      (P.connector e).read (x e.src) (x e.dst) (z e) := by
  funext v
  change P.assemble x z (((endpoints (X := X) e).sumMap
    (Function.Embedding.sigmaMk (β := P.Inner) e)) ((P.connector e).place v)) = _
  rw [Connector.read]
  rcases (P.connector e).place v with (a | b) | t <;> rfl

def assembleEquiv (T : Type) :
    ((∀ i, X i → T) × (∀ e, P.Inner e → T)) ≃ (P.Vertices → T) where
  toFun y := P.assemble y.1 y.2
  invFun f := (fun i a => f (Sum.inl ⟨i,a⟩), fun e t => f (Sum.inr ⟨e,t⟩))
  left_inv _ := rfl
  right_inv f := by funext y; rcases y with ⟨_,_⟩ | ⟨_,_⟩ <;> rfl

variable [Fintype V] [∀ i, Fintype (X i)]

def expansion : Network where
  V := P.Vertices
  L := P.Owners
  ends := P.ends
  loopless := P.loopless

private theorem edge_value_map {I B : Type} (K : SymmetricKernel T) (f : I → B)
    (x : B → T) (a : Sym2 I) :
    K.edgeValue x (a.map f) = K.edgeValue (x ∘ f) a := by
  induction a using Sym2.inductionOn with
  | hf _ _ => rfl

theorem expansion_weight (K : SymmetricKernel T) (x : ∀ i, X i → T) (z : ∀ e, P.Inner e → T) :
    P.expansion.weight K (P.assemble x z) =
      (∏ i, (Network.ofGraph (P.piece i)).weight K (x i)) *
      ∏ e, (Network.ofGraph (P.connector e).graph).weight K
        ((P.connector e).read (x e.src) (x e.dst) (z e)) := by
  change (∏ a : P.Owners, K.edgeValue (P.assemble x z) (P.ends a)) = _
  rw [Fintype.prod_sum_type, Fintype.prod_sigma, Fintype.prod_sigma]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun a _ => ?_
    exact edge_value_map K (P.insertSite i) _ a.val
  · refine Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun a _ => ?_
    rw [ends, edge_value_map, read_link]
    rfl

end
end ETCore.Pieces
