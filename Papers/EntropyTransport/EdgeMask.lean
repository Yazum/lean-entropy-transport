import Papers.EntropyTransport.Support.Composition

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore ETKernel
namespace Collapse
variable {V : Type} {G : SimpleGraph V} {X : V → Type}

def mask (A : Factors G X) (b : Edge G) : Factors G X where
  vertex := A.vertex
  kernel i j h x y := if (⟨s(i,j),h⟩ : Edge G) = b then A.kernel i j h x y else 0
  transpose i j h x y := by
    have he : (⟨s(j,i),h.symm⟩ : Edge G) = ⟨s(i,j),h⟩ := Subtype.ext Sym2.eq_swap
    rw [he,A.transpose]

variable {A : Factors G X}

theorem mask_nonneg (ha : A.Nonnegative) (b : Edge G) :
    ∀ x y, 0 ≤ (mask A b).block x y := by
  intro x y
  simp only [Factors.block,mask]
  split_ifs
  · exact ha.2 _ _ _ _ _
  all_goals exact le_rfl

variable [Fintype V]

theorem mask_sum (A : Factors G X) (x y : Σ i, X i) :
    A.block x y = ∑ b, (mask A b).block x y := by
  simp only [Factors.block,mask]
  by_cases h : G.Adj x.1 y.1
  · simp [h]
  · simp [h]

theorem mask_weight (A : Factors G X) (b : Edge G) (φ : G →g G)
    (x : ∀ i, X (φ i)) :
    ((mask A b).pull φ).weight x =
      if ∀ e, Edge.image φ e = b then (A.pull φ).weight x else 0 := by
  have he (e : Edge G) : ((mask A b).pull φ).edge e x =
      if Edge.image φ e = b then (A.pull φ).edge e x else 0 := by
    have hx : (⟨s(φ e.src,φ e.dst),φ.map_adj e.adj⟩ : Edge G) = Edge.image φ e :=
      Subtype.ext (Edge.image_rep φ e)
    simp only [Factors.edge,Factors.pull,mask,hx]
  unfold Factors.weight
  split
  next h =>
    simp_rw [he,h,if_true]
    rfl
  next h =>
    push Not at h
    obtain ⟨e,hne⟩ := h
    rw [prod_eq_zero (mem_univ e) (by rw [he,if_neg hne]),mul_zero]

variable [∀ i, Fintype (X i)]

def Z (A : Factors G X) (μ : ∀ i, Law (X i)) (φ : G →g G) :=
  (A.pull φ).partition (fun i => μ (φ i))

theorem mask_partition (A : Factors G X) (μ : ∀ i, Law (X i)) (b : Edge G) (φ : G →g G) :
    Z (mask A b) μ φ = if ∀ e, Edge.image φ e = b then Z A μ φ else 0 := by
  unfold Z Factors.partition
  by_cases h : ∀ e, Edge.image φ e = b
  · rw [if_pos h]
    apply Law.expect_congr
    intro x _
    rw [mask_weight,if_pos h]
  · rw [if_neg h]
    refine Eq.trans ?_ (Law.expect_const (Law.independent (fun i => μ (φ i))) 0)
    apply Law.expect_congr
    intro x _
    rw [mask_weight,if_neg h]
end Collapse

#print axioms Collapse.mask_sum
#print axioms Collapse.mask_partition
end
end EntropyTransport
