import Papers.EntropyTransport.EdgeMask

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore
namespace Collapse
variable {V : Type} {G : SimpleGraph V} {X : V → Type}

def rescale (A : Factors G X) (c : Edge G → ℝ) : Factors G X where
  vertex := A.vertex
  kernel i j h x y := c ⟨s(i,j),h⟩ * A.kernel i j h x y
  transpose i j h x y := by
    rw [show (⟨s(j,i),h.symm⟩ : Edge G) = ⟨s(i,j),h⟩ from Subtype.ext Sym2.eq_swap,
      A.transpose]

theorem scale_pos {A : Factors G X} (ha : A.Positive) {c : Edge G → ℝ} (hc : ∀ b, 0 < c b) :
    (rescale A c).Positive :=
  ⟨ha.1, fun i j h x y => mul_pos (hc _) (ha.2 i j h x y)⟩

variable [Fintype V] [∀ i, Fintype (X i)]

theorem scale_partition (A : Factors G X) (μ : ∀ i, Law (X i)) (c : Edge G → ℝ) :
    (rescale A c).partition μ = (∏ b, c b) * A.partition μ := by
  rw [Factors.partition,Factors.partition,← Law.expect_const_mul]
  apply Law.expect_congr
  intro x _
  have he (b : Edge G) : (rescale A c).edge b x = c b * A.edge b x := by
    simp only [Factors.edge,rescale,show (⟨s(b.src,b.dst),b.adj⟩ : Edge G) = b from
      Subtype.ext b.rep]
  simp only [Factors.weight,he,Finset.prod_mul_distrib]
  exact mul_left_comm _ _ _

theorem scale_Z (A : Factors G X) (μ : ∀ i, Law (X i)) (c : Edge G → ℝ) (φ : G →g G) :
    Z (rescale A c) μ φ = (∏ b, c (Edge.image φ b)) * Z A μ φ := by
  have he : (rescale A c).pull φ =
      rescale (A.pull φ) (fun b => c (Edge.image φ b)) := rfl
  rw [Z,he,scale_partition]
  rfl
end Collapse

#print axioms Collapse.scale_partition
#print axioms Collapse.scale_Z
end
end EntropyTransport
