import Papers.EntropyTransport.KernelNorm

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore MeasureTheory ETKernel
namespace Collapse
variable {V T : Type} [Fintype V] [Fintype T] {G : SimpleGraph V}

abbrev WeaklyNorming (G : SimpleGraph V) := Weak G (volume : Measure unitInterval)

def finiteRoot (G : SimpleGraph V) (p : Law T) (K : SymmetricKernel T) : ℝ :=
  (finiteDensity G p.asFinite K) ^ (1 / (Fintype.card (Edge G) : ℝ))

theorem finite_pow (e : Edge G) (p : Law T) (K : SymmetricKernel T)
    (h : ∀ x y, 0 ≤ K x y) :
    finiteRoot G p K ^ Fintype.card (Edge G) = finiteDensity G p.asFinite K := by
  haveI : Nonempty (Edge G) := ⟨e⟩
  rw [finiteRoot,one_div, Real.rpow_inv_natCast_pow
    (finiteDensity_nonneg G p.asFinite K h) Fintype.card_ne_zero]

theorem finite_test [MeasurableSpace T] [MeasurableSingletonClass T] {f : unitInterval → T}
    (hf : Measurable f) (K : SymmetricKernel T) (h : ∀ x y, 0 ≤ K x y) :
    Test volume (K.pullback f) := by
  haveI : Nonempty T := ⟨f 0⟩
  let v := fun z : T × T => K z.1 z.2
  obtain ⟨a,_,ha⟩ := univ.exists_max_image v univ_nonempty
  exact ⟨fun _ _ => h _ _, ((measurable_of_countable v).comp (hf.prodMap hf)).aestronglyMeasurable,
    v a, fun x y => ha (f x,f y) (mem_univ _)⟩

omit [Fintype T] in
theorem plus_pull (K L : SymmetricKernel T) (f : unitInterval → T) :
    (plus K L).pullback f = plus (K.pullback f) (L.pullback f) := rfl

set_option maxHeartbeats 600000 in
theorem finite_triangle (hw : WeaklyNorming G) (p : Law T) (K L : SymmetricKernel T)
    (hk : ∀ x y, 0 ≤ K x y) (hl : ∀ x y, 0 ≤ L x y) :
    finiteRoot G p (plus K L) ≤ finiteRoot G p K + finiteRoot G p L := by
  letI : MeasurableSpace T := ⊤
  haveI : Nonempty T := ⟨p.exists_pos.choose⟩
  obtain ⟨f,hf,he⟩ := Measure.exists_measurable_map_eq p.asFinite.toMeasure
  have hp : MeasurePreserving f volume p.asFinite.toMeasure := ⟨hf,he⟩
  have eq (A : SymmetricKernel T) (h : ∀ x y, 0 ≤ A x y) :
      gauge G volume (A.pullback f) = finiteRoot G p A := by
    rw [(finite_test hf A h).gauge_eq,root,kernelDensity_pullback_finite G volume p.asFinite hp]
    rfl
  rw [← eq (plus K L) (fun x y => add_nonneg (hk x y) (hl x y)),← eq K hk,← eq L hl]
  rw [plus_pull]
  exact hw.triangle (finite_test hf K hk).bounded (finite_test hf L hl).bounded

theorem finite_definite (hw : WeaklyNorming G) (p : Law T) (K : SymmetricKernel T)
    (h : ∀ x y, 0 ≤ K x y) (hz : finiteRoot G p K = 0) (x y : T)
    (hx : 0 < p.val x) (hy : 0 < p.val y) : K x y = 0 := by
  letI : MeasurableSpace T := ⊤
  haveI : Nonempty T := ⟨x⟩
  obtain ⟨f,hf,he⟩ := Measure.exists_measurable_map_eq p.asFinite.toMeasure
  have hp : MeasurePreserving f volume p.asFinite.toMeasure := ⟨hf,he⟩
  have ht := finite_test hf K h
  have h0 : gauge G volume (K.pullback f) = 0 := by
    rw [ht.gauge_eq,root,kernelDensity_pullback_finite G volume p.asFinite hp]
    exact hz
  have ha := (hw.definite ht.bounded).mp h0
  have hm := hp.prod hp
  have hh : ∀ᵐ z ∂(p.asFinite.toMeasure.prod p.asFinite.toMeasure), values K z = 0 := by
    rw [← hm.map_eq,ae_map_iff hm.measurable.aemeasurable (Set.toFinite _).measurableSet]
    exact ha
  have hs : (p.asFinite.toMeasure.prod p.asFinite.toMeasure) {(x,y)} ≠ 0 := by
    rw [← Set.singleton_prod_singleton,Measure.prod_prod]
    simp only [FiniteProbability.toMeasure_singleton]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr hx).ne' (ENNReal.ofReal_pos.mpr hy).ne'
  by_contra hc
  exact hs (measure_mono_null (Set.singleton_subset_iff.mpr hc) (ae_iff.mp hh))
end Collapse

#print axioms Collapse.finite_triangle
#print axioms Collapse.finite_definite
end
end EntropyTransport
