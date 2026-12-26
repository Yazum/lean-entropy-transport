import Papers.EntropyTransport.Support.Network

open scoped Classical
open ETKernel

namespace ETCore
noncomputable section

structure Connector (A B : Type) where
  V : Type
  Inner : Type
  [vertices : Fintype V]
  [privateSlots : Fintype Inner]
  graph : SimpleGraph V
  place : V ↪ ((A ⊕ B) ⊕ Inner)
  full : ∀ z, Sum.inr z ∈ Set.range place

attribute [instance] Connector.vertices Connector.privateSlots

namespace Connector

variable {A B T : Type}

def ofTuples {m n : ℕ} {I : Type} [Fintype I] (l : Fin m ↪ A) (r : Fin n ↪ B)
    (H : SimpleGraph ((Fin m ⊕ Fin n) ⊕ I)) : Connector A B where
  V := (Fin m ⊕ Fin n) ⊕ I
  Inner := I
  graph := H
  place := (l.sumMap r).sumMap (Function.Embedding.refl I)
  full z := ⟨Sum.inr z, rfl⟩

def flip (C : Connector A B) : Connector B A where
  V := C.V
  Inner := C.Inner
  graph := C.graph
  place := C.place.trans ((Equiv.sumComm A B).sumCongr (Equiv.refl C.Inner)).toEmbedding
  full z := by
    obtain ⟨x, hx⟩ := C.full z
    exact ⟨x, congrArg ((Equiv.sumComm A B).sumCongr (Equiv.refl C.Inner)) hx⟩

theorem flip_flip (C : Connector A B) : C.flip.flip = C := by
  have he : C.flip.flip.place = C.place := by
    ext x
    change (Equiv.sumCongr (Equiv.sumComm B A) (Equiv.refl C.Inner))
      ((Equiv.sumCongr (Equiv.sumComm A B) (Equiv.refl C.Inner)) (C.place x)) = C.place x
    rcases C.place x with (a | b) | z <;> rfl
  unfold flip at he ⊢
  dsimp only at he ⊢
  congr 1

def read (C : Connector A B) (a : A → T) (b : B → T) (z : C.Inner → T) (v : C.V) :=
  Sum.elim (Sum.elim a b) z (C.place v)

theorem read_flip (C : Connector A B) (a : A → T) (b : B → T) (z : C.Inner → T) :
    C.flip.read b a z = C.read a b z := by
  funext v
  change Sum.elim (Sum.elim b a) z
    ((Equiv.sumCongr (Equiv.sumComm A B) (Equiv.refl C.Inner)) (C.place v)) = _
  rw [read]
  rcases C.place v with (x | y) | t <;> rfl

end Connector

structure Pieces {V : Type} (G : SimpleGraph V) (X : V → Type) where
  piece : ∀ i, SimpleGraph (X i)
  link : ∀ i j, G.Adj i j → Connector (X i) (X j)
  reverse : ∀ i j (e : G.Adj i j), link j i e.symm = (link i j e).flip

namespace Pieces

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V} {X : V → Type}

def ordered [LinearOrder V] (P : ∀ i, SimpleGraph (X i))
    (C : ∀ i j, G.Adj i j → i < j → Connector (X i) (X j)) : Pieces G X where
  piece := P
  link i j h := if e : i < j then C i j h e else (C j i h.symm (lt_of_le_of_ne
    (le_of_not_gt e) h.ne.symm)).flip
  reverse i j h := by
    rcases h.ne.lt_or_gt with e | e
    · rw [dif_neg e.not_gt, dif_pos e]
    · rw [dif_pos e, dif_neg e.not_gt, Connector.flip_flip]

def pull (P : Pieces G X) (φ : F →g G) : Pieces F (fun u => X (φ u)) where
  piece u := P.piece (φ u)
  link u v h := P.link (φ u) (φ v) (φ.map_adj h)
  reverse _ _ _ := P.reverse _ _ _

end Pieces
end
end ETCore
