import Papers.EntropyTransport.Renaming

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore
namespace Assembly
variable {A V U : Type} {G : SimpleGraph V} {F : SimpleGraph U}

/-- The connector can be relabelled but the two attachments stay at the
specified positions of the vertex pieces. -/
structure Placed (C D : Connector A A) where
  f : C.graph ≃g D.graph
  z : C.Inner ≃ D.Inner
  comm : ∀ v, D.place (f v) = Sum.map id z (C.place v)

def sameEdge {D E : SimpleGraph A} (h : D = E) : Edge D ≃ Edge E :=
  ⟨fun a => ⟨a.val, by rw [← h]; exact a.property⟩,
   fun b => ⟨b.val, by rw [h]; exact b.property⟩, fun _ => rfl,fun _ => rfl⟩

variable (P Q : Pieces G (fun _ => A))
    (d : ∀ i, P.piece i = Q.piece i)
    (j : ∀ e, Placed (P.connector e) (Q.connector e))

def vertices : P.Vertices ≃ Q.Vertices :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrRight fun e => (j e).z)

def owners : P.Owners ≃ Q.Owners :=
  Equiv.sumCongr (Equiv.sigmaCongrRight fun i => sameEdge (d i))
    (Equiv.sigmaCongrRight fun e => (j e).f.mapEdgeSet)

theorem insert_comm (e : Edge G) :
    Q.insertLink e ∘ (j e).f = vertices P Q j ∘ P.insertLink e := by
  funext x
  change ((Pieces.endpoints (X := fun _ => A) e).sumMap
      (Function.Embedding.sigmaMk (β := Q.Inner) e)) ((Q.connector e).place ((j e).f x)) =
    vertices P Q j (((Pieces.endpoints (X := fun _ => A) e).sumMap
      (Function.Embedding.sigmaMk (β := P.Inner) e)) ((P.connector e).place x))
  rw [(j e).comm]
  rcases (P.connector e).place x with (a|b)|z <;> rfl

theorem ends_comm (a : P.Owners) :
    Q.ends (owners P Q d j a) = (P.ends a).map (vertices P Q j) := by
  rcases a with ⟨i,b⟩|⟨e,b⟩
  · change Sym2.map (Q.insertSite i) b.val =
      Sym2.map (vertices P Q j) (Sym2.map (P.insertSite i) b.val)
    rw [Sym2.map_map]
    rfl
  · change Sym2.map (Q.insertLink e) (Sym2.map (j e).f b.val) =
      Sym2.map (vertices P Q j) (Sym2.map (P.insertLink e) b.val)
    rw [Sym2.map_map,Sym2.map_map,insert_comm]

variable [Fintype A] [Fintype V] [Fintype U]
def rename : Renaming P.expansion Q.expansion :=
  ⟨vertices P Q j,owners P Q d j,ends_comm P Q d j⟩

/-- Compare every ordered occurrence, so the hypothesis includes
orientation reversal with the attachments fixed. -/
structure Uniform (P : Pieces G (fun _ => A)) : Prop where
  same : ∀ i k, P.piece i = P.piece k
  placed : ∀ i k (h : G.Adj i k) l m (h' : G.Adj l m),
    Nonempty (Placed (P.link i k h) (P.link l m h'))

def source_rename (h : Uniform P) (φ ψ : F →g G) :
    Renaming (P.pull φ).expansion (P.pull ψ).expansion :=
  rename _ _ (fun i => h.same (φ i) (ψ i))
    (fun e => Classical.choice (h.placed _ _ (φ.map_adj e.adj) _ _ (ψ.map_adj e.adj)))
end Assembly

#print axioms Assembly.ends_comm
#print axioms Assembly.source_rename
end
end EntropyTransport
