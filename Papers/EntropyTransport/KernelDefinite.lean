import Papers.EntropyTransport.KernelNorm

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore MeasureTheory ETKernel
namespace Collapse
variable {V Ω : Type} [Fintype V] {G : SimpleGraph V} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K L : SymmetricKernel Ω}

theorem gauge_congr (G : SimpleGraph V) (h : values K =ᵐ[μ.prod μ] values L) :
    gauge G μ K = gauge G μ L := by
  have ha : ∀ᵐ x ∂(Measure.pi fun _ : V => μ), ∀ e : Edge G,
      K (x e.src) (x e.dst) = L (x e.src) (x e.dst) := by
    rw [MeasureTheory.ae_all_iff]
    exact fun e => (ETCore.pair_preserving (fun _ => μ) e.adj.ne).quasiMeasurePreserving.ae h
  unfold gauge root
  rw [← monochrome,← monochrome]
  congr 1
  apply integral_congr_ae
  filter_upwards [ha] with x hx
  rw [colored_weight,colored_weight]
  exact prod_congr rfl fun e _ => congrArg abs (hx e)

omit [IsProbabilityMeasure μ] in
theorem gauge_scale (e : Edge G) (h : Bounded μ K) (c : ℝ) :
    gauge G μ (K.scale c) = |c| * gauge G μ K := by
  haveI : Nonempty (Edge G) := ⟨e⟩
  have hs : magnitude (K.scale c) = (magnitude K).scale |c| := by
    suffices hh : ∀ (A B : SymmetricKernel Ω), (∀ x y, A x y = B x y) → A = B from
      hh _ _ (fun x y => abs_mul c (K x y))
    rintro ⟨a,ha⟩ ⟨b,hb⟩ hab
    have he : a = b := funext fun x => funext fun y => hab x y
    subst b
    rfl
  rw [gauge,gauge,hs,root,root,kernelDensity_scale,Real.mul_rpow (by positivity)
    (test_density G h.test),one_div]
  have hn : G.edgeSet.ncard = Fintype.card (Edge G) := Nat.card_eq_fintype_card
  rw [hn, Real.pow_rpow_inv_natCast (abs_nonneg c) Fintype.card_ne_zero]

theorem single_integral (e : Edge G) (h : Test μ K) :
    mixed μ (fun b : Edge G => if e = b then K else SymmetricKernel.const 1) =
      ∫ z : Ω × Ω, K z.1 z.2 ∂μ.prod μ := by
  let π := fun x : V → Ω => (x e.src,x e.dst)
  have hp : MeasurePreserving π (Measure.pi fun _ => μ) (μ.prod μ) :=
    ETCore.pair_preserving (fun _ => μ) e.adj.ne
  have hm : AEStronglyMeasurable (values K) ((Measure.pi fun _ => μ).map π) := by
    rw [hp.map_eq]
    exact h.meas
  refine Eq.trans ?_ ((integral_map hp.measurable.aemeasurable hm).symm.trans ?_)
  · unfold mixed Factors.integral
    congr 1
    funext x
    rw [colored_weight,prod_eq_single e]
    · rw [if_pos rfl]
      rfl
    · intro b _ hb
      rw [if_neg (Ne.symm hb)]
      rfl
    · simp
  · rw [hp.map_eq]
    rfl

theorem gauge_definite (e : Edge G) (hh : Holder G μ) (h : Bounded μ K) :
    gauge G μ K = 0 ↔ values K =ᵐ[μ.prod μ] 0 := by
  haveI : Nonempty (Edge G) := ⟨e⟩
  constructor
  · intro hz
    let f := fun b : Edge G => if e = b then magnitude K else SymmetricKernel.const 1
    have hf (b : Edge G) : Test μ (f b) := by
      unfold f
      split
      · exact h.test
      · exact ⟨fun _ _ => zero_le_one,aestronglyMeasurable_const,1,fun _ _ => le_rfl⟩
    have hle := hh f hf
    rw [Finset.prod_eq_zero (mem_univ e) (by rw [show f e = magnitude K from if_pos rfl]; exact hz),
      show mixed μ f = _ from single_integral e h.test] at hle
    have hi : Integrable (values (magnitude K)) (μ.prod μ) := by
      obtain ⟨B,hB⟩ := h.bound
      exact (integrable_const B).mono' h.test.meas
        (Filter.Eventually.of_forall fun z => by
          simpa only [Real.norm_eq_abs,values,magnitude,abs_abs] using hB z.1 z.2)
    have he := (integral_eq_zero_iff_of_nonneg (fun z : Ω × Ω => h.test.nonneg z.1 z.2) hi).mp
      (le_antisymm hle (integral_nonneg fun z => h.test.nonneg _ _))
    filter_upwards [he] with z hz'
    exact abs_eq_zero.mp hz'
  · intro hz
    have he : values K =ᵐ[μ.prod μ] values (SymmetricKernel.const 0) := hz
    rw [gauge_congr G he]
    have ht : Test μ (SymmetricKernel.const 0) :=
      ⟨fun _ _ => le_rfl,aestronglyMeasurable_const,0,fun _ _ => le_rfl⟩
    have hn : G.edgeSet.ncard = Fintype.card (Edge G) := Nat.card_eq_fintype_card
    rw [ht.gauge_eq,root,kernelDensity_const,hn,zero_pow Fintype.card_ne_zero,
      Real.zero_rpow (by positivity)]
end Collapse

#print axioms Collapse.gauge_congr
#print axioms Collapse.gauge_scale
#print axioms Collapse.gauge_definite
end
end EntropyTransport
