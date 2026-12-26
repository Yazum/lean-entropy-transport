import Papers.EntropyTransport.Aligned

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore
namespace Collapse
variable {V : Type} [Fintype V] {G : SimpleGraph V}
    {X Y : V → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

theorem tensor_Z (A : Factors G X) (B : Factors G Y) (μ : ∀ i, Law (X i))
    (ν : ∀ i, Law (Y i)) (φ : G →g G) :
    Z (A.tensor B) (fun i => (μ i).tensor (ν i)) φ = Z A μ φ * Z B ν φ :=
  (A.pull φ).tensor_partition (B.pull φ) (fun i => μ (φ i)) (fun i => ν (φ i))

theorem composed_Z (A : Factors G X) (μ : ∀ i, Law (X i)) (ψ φ : G →g G) :
    Z (A.pull ψ) (fun i => μ (ψ i)) φ = Z A μ (ψ.comp φ) := rfl

/-- One extra tensor factor aligns all the maximal directions. -/
theorem rectangular (hw : WeaklyNorming G) (hc : G.Connected) (e : Edge G) (S : Sides G)
    {A : Factors G X} (ha : A.Test) (μ : ∀ i, Law (X i)) :
    Real.log (A.partition μ) ≤
      (1 / (Fintype.card (Edge G) : ℝ)) * ∑ b, Real.log (Z A μ (S.straight b)) := by
  haveI : Nonempty (Edge G) := ⟨e⟩
  let r := fun b => Z A μ (S.flipped b) / Z A μ (S.straight b)
  obtain ⟨b,_,hb⟩ := univ.exists_max_image r univ_nonempty
  let ψ := S.flipped b
  let ν := fun i => μ (ψ i)
  let C := A.tensor (A.pull ψ)
  let σ := fun i => (μ i).tensor (ν i)
  have hC : C.Test := ha.tensor (ha.pull ψ)
  have ht (d : Edge G) : Z C σ (S.straight d) = Z A μ (S.straight d) * Z A μ ψ := by
    rw [show Z C σ _ = _ from tensor_Z A (A.pull ψ) μ ν (S.straight d)]
    unfold ν ψ
    rw [composed_Z,S.flip_straight]
  have hf (d : Edge G) : Z C σ (S.flipped d) = Z A μ (S.flipped d) * Z A μ (S.straight b) := by
    rw [show Z C σ _ = _ from tensor_Z A (A.pull ψ) μ ν (S.flipped d)]
    unfold ν ψ
    rw [composed_Z,S.flip_flipped]
  have hh (d : Edge G) : Z C σ (S.flipped d) ≤ Z C σ (S.straight d) := by
    rw [hf,ht,mul_comm (Z A μ (S.straight d))]
    exact (div_le_div_iff₀ (Zpos ha.pos μ _) (Zpos ha.pos μ _)).mp (hb d (mem_univ _))
  have h := aligned hw hc e S hC.plain hC.pos hh
  have hz := Zpos ha.pos μ ψ
  have hpart : C.partition σ = A.partition μ * Z A μ ψ := A.tensor_partition _ _ _
  rw [hpart, Real.log_mul (ha.pos.partition μ).ne' hz.ne'] at h
  simp_rw [ht,fun d => Real.log_mul (Zpos ha.pos μ (S.straight d)).ne' hz.ne',
    sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at h
  rw [mul_add, ← mul_assoc, one_div, inv_mul_cancel₀ (by positivity), one_mul] at h
  rw [one_div]
  exact (add_le_add_iff_right _).mp h
end Collapse

#print axioms Collapse.rectangular
end
end EntropyTransport
