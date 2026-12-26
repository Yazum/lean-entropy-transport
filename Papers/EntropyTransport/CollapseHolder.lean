import Papers.EntropyTransport.SymmetricTests

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore MeasureTheory ETKernel
namespace Collapse
variable {V Ω : Type} [Fintype V] {G : SimpleGraph V} [MeasurableSpace Ω]
    {w : Law (G →g G)} {K : Edge G → SymmetricKernel Ω} {μ : Measure Ω}

def decoration (w : Law (G →g G)) (K : Edge G → SymmetricKernel Ω) :
    Decoration w (fun _ => Ω) := fun φ => (colored K).pull φ.val

theorem collapse_integral (e : Edge G) (φ : w.Atoms) (hφ : Good φ.val) :
    (decoration w K φ).integral (fun _ => μ) = kernelDensity G μ (K (Edge.image φ.val e)) := by
  rw [← monochrome]
  unfold mixed Factors.integral
  congr 1
  funext x
  rw [colored_weight,Factors.weight]
  have hv (i : V) : (decoration w K φ).vertex i (x i) = 1 := rfl
  simp only [hv,prod_const_one, one_mul]
  apply prod_congr rfl
  intro b _
  change K ⟨s(φ.val b.src,φ.val b.dst),φ.val.map_adj b.adj⟩ _ _ = _
  rw [show (⟨s(φ.val b.src,φ.val b.dst),φ.val.map_adj b.adj⟩ : Edge G) = Edge.image φ.val e
    from (Subtype.ext (Edge.image_rep φ.val b)).trans (hφ b e)]

theorem pull_combined (hw : Certificate w 1) (hall : ∀ φ : w.Atoms, Good φ.val)
    (e : Edge G) (h : ∀ b, Test μ (K b)) (x : V → Ω) :
    (decoration w K).combined 1 x = (colored K).weight x := by
  have hA := (colored_ok h).nonneg
  let f := fun b => (colored K).edge b x
  have hf (b : Edge G) : 0 ≤ f b := hA.2 b.src b.dst b.adj _ _
  have hh (φ : w.Atoms) :
      (decoration w K φ).weight (fun u => x (φ.val u)) = ∏ b, f (Edge.image φ.val b) := by
    rw [Factors.weight]
    have hv (i : V) : (decoration w K φ).vertex i (x (φ.val i)) = 1 := rfl
    simp only [hv,prod_const_one,one_mul]
    exact prod_congr rfl fun b _ => (colored K).pull_edge φ.val b x
  simp only [Decoration.combined,div_one,hh]
  refine (collapse_product hw hall e f hf).trans ?_
  rw [Factors.weight,show (∏ i, (colored K).vertex i (x i)) = 1 from prod_eq_one (fun _ _ => rfl),
    one_mul]

def Holder (G : SimpleGraph V) (μ : Measure Ω) : Prop :=
  ∀ K : Edge G → SymmetricKernel Ω, (∀ b, Test μ (K b)) →
    mixed μ K ≤ ∏ b, (kernelDensity G μ (K b)) ^ (1 / (Fintype.card (Edge G) : ℝ))

theorem holder_of_collapse (hG : ∀ i, ∃ j, G.Adj i j) (e : Edge G)
    (hw : Certificate w 1) {φ : G →g G} (hwφ : 0 < w.val φ) (hφ : Good φ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] : Holder G μ := by
  obtain ⟨u,hu,hall,_⟩ := concentration hG hw hwφ hφ
  intro K h
  have hg := Decoration.independent_integral (D := decoration u K) (ν := fun _ => μ)
    hu zero_lt_one hG hG (fun ψ => pull_ok h ψ.val)
  simp only [Real.rpow_one,pull_combined hu hall e h,
    fun ψ => collapse_integral (K := K) (μ := μ) e ψ (hall ψ)] at hg
  exact hg.trans_eq (uniform_product hu hall e (fun b => kernelDensity G μ (K b))
    (fun b => test_density G (h b)))
end Collapse

#print axioms Collapse.holder_of_collapse
end
end EntropyTransport
