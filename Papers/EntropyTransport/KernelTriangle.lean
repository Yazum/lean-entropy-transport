import Papers.EntropyTransport.KernelNorm

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore MeasureTheory ETKernel
namespace Collapse
variable {V Ω : Type} [Fintype V] {G : SimpleGraph V} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K L : SymmetricKernel Ω}

/-- Expand the mixed integral into all edge colorings and apply the
Hölder estimate once per coloring. -/
theorem color_sum (hh : Holder G μ) {D : SymmetricKernel Ω}
    (hd : Test μ D) {I : Type} [Fintype I] (f : I → SymmetricKernel Ω)
    (hf : ∀ i, Test μ (f i)) (hle : ∀ x y, D x y ≤ ∑ i, f i x y) :
    kernelDensity G μ D ≤ (∑ i, root G μ (f i)) ^ Fintype.card (Edge G) := by
  let C := Fintype.piFinset (fun _ : Edge G => (univ : Finset I))
  have hi (a : Edge G → I) : Integrable (colored (G := G) (f ∘ a)).weight
      (Measure.pi fun _ => μ) :=
    (colored_ok (K := f ∘ a) (G := G) (fun b => hf (a b))).integrable
  have hg := (colored_ok (G := G) (K := fun _ => D) (fun _ => hd)).integrable
  rw [← monochrome]
  calc
    _ ≤ ∫ x, ∑ a ∈ C, (colored (G := G) (f ∘ a)).weight x ∂(Measure.pi fun _ => μ) := by
      apply integral_mono hg (integrable_finsetSum _ fun a _ => hi a)
      intro x
      simp only [colored_weight,Function.comp_apply]
      rw [show (∑ a ∈ C, ∏ b : Edge G, f (a b) (x b.src) (x b.dst)) =
          ∏ b : Edge G, ∑ i, f i (x b.src) (x b.dst) from
        Finset.sum_prod_piFinset univ (fun (b : Edge G) (i : I) => f i (x b.src) (x b.dst))]
      exact Finset.prod_le_prod (fun _ _ => hd.nonneg _ _) (fun _ _ => hle _ _)
    _ ≤ ∑ a ∈ C, ∏ b : Edge G, root G μ (f (a b)) := by
      rw [integral_finsetSum _ (fun a _ => hi a)]
      exact Finset.sum_le_sum fun a _ => hh (f ∘ a) (fun b => hf (a b))
    _ = _ := by
      rw [show (∑ a ∈ C, ∏ b : Edge G, root G μ (f (a b))) =
          ∏ _b : Edge G, ∑ i, root G μ (f i) from
        Finset.sum_prod_piFinset univ (fun (_ : Edge G) (i : I) => root G μ (f i)),prod_const,card_univ]

theorem triangle (e : Edge G) (hh : Holder G μ) (h : Bounded μ K) (g : Bounded μ L) :
    gauge G μ (plus K L) ≤ gauge G μ K + gauge G μ L := by
  haveI : Nonempty (Edge G) := ⟨e⟩
  let f : Bool → SymmetricKernel Ω := fun i => if i then magnitude K else magnitude L
  have hf : ∀ i, Test μ (f i) := by
    rintro (_|_)
    · exact g.test
    · exact h.test
  have ha (x y : Ω) : magnitude (plus K L) x y ≤ ∑ i, f i x y := by
    rw [Fintype.sum_bool]
    exact abs_add_le _ _
  have hc := color_sum hh (h.add g).test f hf ha
  rw [Fintype.sum_bool, ← root_pow e (h.add g).test] at hc
  exact le_of_pow_le_pow_left₀ Fintype.card_ne_zero
    (add_nonneg (root_nonneg h.test G) (root_nonneg g.test G)) hc
end Collapse

#print axioms Collapse.color_sum
#print axioms Collapse.triangle
end
end EntropyTransport
