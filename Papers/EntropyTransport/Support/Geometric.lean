import Papers.EntropyTransport.Support.Transport

open scoped Classical
open ETBase

namespace ETCore
noncomputable section

variable {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}
variable {X : V → Type} {w : Law (F →g G)}

theorem Law.restrict_expect (p : Law U) (f : U → ℝ) :
    p.restrict.expect (fun a => f a.val) = p.expect f := by
  unfold expect finiteExpectation
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
  intro x hx
  have h : p.val x = 0 := le_antisymm (not_lt.mp fun hp => hx ⟨⟨x,hp⟩,rfl⟩) (p.nonneg _)
  rw [h, zero_mul]

abbrev Decoration (w : Law (F →g G)) (X : V → Type) :=
  (φ : w.Atoms) → Factors F (fun u => X (φ.val u))

namespace Decoration

variable (D : Decoration w X) (c : ℝ)

def vertex (i : V) (x : ∀ j, X j) :=
  ∏ φ : w.Atoms, ∏ u : U, if φ.val u = i then
    ((D φ).vertex u (x (φ.val u))) ^ (w.val φ.val / c) else 1

def edge (b : Edge G) (x : ∀ j, X j) :=
  ∏ φ : w.Atoms, ∏ e : Edge F, if Edge.image φ.val e = b then
    ((D φ).edge e (fun u => x (φ.val u))) ^ (w.val φ.val / c) else 1

theorem vertex_congr {i : V} {x y : ∀ j, X j} (h : x i = y i) :
    D.vertex c i x = D.vertex c i y := by
  refine Finset.prod_congr rfl fun φ _ => Finset.prod_congr rfl fun u _ => ?_
  split_ifs with hi
  · have he : x (φ.val u) = y (φ.val u) := by rw [hi]; exact h
    rw [he]
  · rfl

theorem edge_congr {i j : V} {b : Edge G} (hb : s(i,j) = b.val)
    {x y : ∀ k, X k} (hi : x i = y i) (hj : x j = y j) :
    D.edge c b x = D.edge c b y := by
  refine Finset.prod_congr rfl fun φ _ => Finset.prod_congr rfl fun e _ => ?_
  split_ifs with he
  · have hr := Edge.image_rep φ.val e
    rw [he, ← hb] at hr
    have h : ∀ k, k = i ∨ k = j → x k = y k := by
      rintro _ (rfl | rfl)
      · exact hi
      · exact hj
    have l : x (φ.val e.src) = y (φ.val e.src) := h _ (by
      rcases Sym2.eq_iff.mp hr with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1)
    have r : x (φ.val e.dst) = y (φ.val e.dst) := h _ (by
      rcases Sym2.eq_iff.mp hr with h | h
      · exact Or.inr h.2
      · exact Or.inl h.2)
    simp only [Factors.edge, l, r]
  · rfl

def target (x₀ : ∀ i, X i) : Factors G X where
  vertex i a := D.vertex c i (Function.update x₀ i a)
  kernel i j h a b := D.edge c ⟨s(i,j), h⟩ (Function.update (Function.update x₀ i a) j b)
  transpose i j h a b := by
    rw [Function.update_comm h.ne,
      show (⟨s(i,j), h⟩ : Edge G) = ⟨s(j,i), h.symm⟩ from Subtype.ext Sym2.eq_swap]

theorem target_vertex (x₀ x : ∀ i, X i) (i : V) :
    (D.target c x₀).vertex i (x i) = D.vertex c i x :=
  D.vertex_congr c (Function.update_self i (x i) x₀)

theorem target_edge (x₀ x : ∀ i, X i) (b : Edge G) :
    (D.target c x₀).edge b x = D.edge c b x := by
  unfold Factors.edge target
  dsimp only
  rw [show (⟨s(b.src,b.dst), b.adj⟩ : Edge G) = b from Subtype.ext b.rep]
  exact D.edge_congr c b.rep (by rw [Function.update_of_ne b.adj.ne, Function.update_self])
    (Function.update_self _ _ _)

theorem target_positive (x₀ : ∀ i, X i) (h : ∀ φ, (D φ).Positive) :
    (D.target c x₀).Positive := by
  constructor
  · intro i a
    refine Finset.prod_pos fun φ _ => Finset.prod_pos fun u _ => ?_
    split
    · exact Real.rpow_pos_of_pos ((h φ).1 u _) _
    · exact one_pos
  · intro i j e a b
    refine Finset.prod_pos fun φ _ => Finset.prod_pos fun f _ => ?_
    split
    · exact Real.rpow_pos_of_pos ((h φ).2 _ _ f.adj _ _) _
    · exact one_pos

end Decoration
end
end ETCore
