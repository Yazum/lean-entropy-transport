import Papers.EntropyTransport.Concentration

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore ETBase
namespace Collapse

variable {V : Type} [Fintype V] {G : SimpleGraph V} {w : Law (G →g G)}

theorem uniform_product (hw : Certificate w 1) (hall : ∀ φ : w.Atoms, Good φ.val)
    (e : Edge G) (f : Edge G → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∏ φ : w.Atoms, (f (Edge.image φ.val e)) ^ w.val φ.val =
      ∏ b, (f b) ^ (1 / (Fintype.card (Edge G) : ℝ)) := by
  have h (b : Edge G) :
      (f b) ^ (1 / (Fintype.card (Edge G) : ℝ)) =
        ∏ φ : w.Atoms, if Edge.image φ.val e = b then (f b) ^ w.val φ.val else 1 := by
    rw [← edge_uniform hw hall e b]
    unfold Law.expect finiteExpectation
    rw [Real.rpow_sum_of_nonneg (hf b)
      (fun φ _ => mul_nonneg (w.restrict.nonneg φ) (by split <;> norm_num))]
    apply prod_congr rfl
    intro φ _
    split
    · rw [mul_one]
      rfl
    · rw [mul_zero,Real.rpow_zero]
  simp_rw [h]
  rw [prod_comm]
  exact prod_congr rfl fun φ _ => by simp

theorem collapse_product (hw : Certificate w 1) (hall : ∀ φ : w.Atoms, Good φ.val)
    (e : Edge G) (f : Edge G → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∏ φ : w.Atoms, (∏ b : Edge G, f (Edge.image φ.val b)) ^ w.val φ.val = ∏ b, f b := by
  haveI : Nonempty (Edge G) := ⟨e⟩
  have he (φ : w.Atoms) : (∏ b : Edge G, f (Edge.image φ.val b)) =
      f (Edge.image φ.val e) ^ Fintype.card (Edge G) := by
    rw [← card_univ,← prod_const]
    exact prod_congr rfl fun b _ => congrArg f (hall φ b e)
  simp_rw [he]
  rw [uniform_product hw hall e (fun b => f b ^ Fintype.card (Edge G))
    (fun b => pow_nonneg (hf b) _)]
  apply prod_congr rfl
  intro b _
  rw [← Real.rpow_natCast,← Real.rpow_mul (hf b), mul_one_div_cancel (by positivity), Real.rpow_one]

end Collapse

#print axioms Collapse.uniform_product
#print axioms Collapse.collapse_product
end
end EntropyTransport
