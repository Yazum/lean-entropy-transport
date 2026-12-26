import Papers.EntropyTransport.Support.ForestOrder
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

open scoped Classical
open SimpleGraph
namespace ETCore.Forest
noncomputable section

variable {V X : Type} {G : SimpleGraph V} {S : Finset (Edge G)} {U : Finset V}

def cc (S : Finset (Edge G)) := Nat.card (selected S).ConnectedComponent

def Agrees (S : Finset (Edge G)) (f : V → X) : Prop :=
  ∀ e ∈ S, f e.src = f e.dst

abbrev Labels (S : Finset (Edge G)) (X : Type) := {f : V → X // Agrees S f}

theorem agree_rep {f : V → X} {e : Edge G} {x y : V} (h : s(x,y) = e.val) :
    f e.src = f e.dst ↔ f x = f y := by
  rcases Edge.flip_cases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact eq_comm

theorem Agrees.walk {f : V → X} (h : Agrees S f) {i j : V}
    (w : (selected S).Walk i j) : f i = f j := by
  induction w with
  | nil => rfl
  | cons ha _ ih =>
    obtain ⟨e,he,hr⟩ := ha
    exact ((agree_rep hr).mp (h e he)).trans ih

def componentLabels (S : Finset (Edge G)) (X : Type) :
    Labels S X ≃ ((selected S).ConnectedComponent → X) where
  toFun f := ConnectedComponent.lift f.val fun _ _ w _ => f.property.walk w
  invFun a := ⟨a ∘ (selected S).connectedComponentMk, fun e he => congrArg a
    (ConnectedComponent.connectedComponentMk_eq_of_adj ((mem_selected e).mpr he))⟩
  left_inv _ := rfl
  right_inv _ := by
    funext c
    induction c using ConnectedComponent.ind with
    | _ => rfl

theorem labels_card [Fintype V] [Fintype X] (S : Finset (Edge G)) :
    Nat.card (Labels S X) = Fintype.card X ^ cc S := by
  rw [Nat.card_congr (componentLabels S X),Nat.card_fun,cc,Nat.card_eq_fintype_card (α := X)]

theorem Agrees.update {x : V} (h : Order G U S) (hx : x ∉ U)
    {f : V → X} (hf : Agrees S f) (a : X) : Agrees S (Function.update f x a) := by
  intro e he
  have hs := h.inside e he
  have h₁ : e.src ≠ x := fun hc => hx (hc ▸ hs e.present.1)
  have h₂ : e.dst ≠ x := fun hc => hx (hc ▸ hs e.present.2)
  rw [Function.update_of_ne h₁,Function.update_of_ne h₂]
  exact hf e he

def leafLabels (X : Type) {x y : V} {e : Edge G} (h : Order G U S) (hx : x ∉ U)
    (hr : s(x,y) = e.val) : Labels S X ≃ Labels (insert e S) X × X where
  toFun f := (⟨Function.update f.val x (f.val y), by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · apply (agree_rep hr).mpr
      rw [Function.update_self, Function.update_of_ne (Edge.of_rep hr).ne.symm]
    · exact Agrees.update h hx f.property _ d hd⟩, f.val x)
  invFun g := ⟨Function.update g.1.val x g.2,
    Agrees.update h hx (fun d hd => g.1.property d (Finset.mem_insert_of_mem hd)) _⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    by_cases hi : i = x <;> simp [hi]
  right_inv g := by
    apply Prod.ext
    · apply Subtype.ext
      have hg := (agree_rep hr).mp (g.1.property e (Finset.mem_insert_self _ _))
      change Function.update (Function.update g.1.val x g.2) x
        (Function.update g.1.val x g.2 y) = g.1.val
      rw [Function.update_of_ne (Edge.of_rep hr).ne.symm, Function.update_idem, ← hg]
      exact Function.update_eq_self _ _
    · change Function.update g.1.val x g.2 x = g.2
      rw [Function.update_self]

theorem Order.label_count [Fintype V] [Fintype X] (h : Order G U S) :
    Nat.card (Labels S X) * Fintype.card X ^ S.card = Fintype.card X ^ Fintype.card V := by
  induction h with
  | empty =>
    have h₀ : ∀ f : V → X, Agrees (∅ : Finset (Edge G)) f := by simp [Agrees]
    rw [Finset.card_empty,pow_zero,mul_one,Nat.card_congr (Equiv.subtypeUnivEquiv h₀),
      Nat.card_fun,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  | root _ _ ih => exact ih
  | @leaf U S x y e h hx _ hr he ih =>
    rw [Nat.card_congr (leafLabels X h hx hr), Nat.card_prod,
      Nat.card_eq_fintype_card (α := X), mul_assoc] at ih
    rw [Finset.card_insert_of_notMem he, pow_succ', ih]

theorem card_add_cc [Fintype V] (h : (selected S).IsAcyclic) :
    S.card + cc S = Fintype.card V := by
  have he := (spanning_order h).label_count (X := Fin 2)
  rw [labels_card, Fintype.card_fin, ← pow_add, add_comm] at he
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) he

end
end ETCore.Forest
