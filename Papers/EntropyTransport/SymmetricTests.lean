import Papers.EntropyTransport.FiberProduct
import Papers.EntropyTransport.Support.IntegralDecorated
import Papers.EntropyTransport.Support.KernelBridge

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore MeasureTheory ETKernel
namespace Collapse
variable {V Ω : Type} [Fintype V] {G : SimpleGraph V}

def colored (K : Edge G → SymmetricKernel Ω) : Factors G (fun _ => Ω) where
  vertex _ _ := 1
  kernel i j h := K ⟨s(i,j),h⟩
  transpose i j h a b := by
    have he : (⟨s(j,i),h.symm⟩ : Edge G) = ⟨s(i,j),h⟩ := Subtype.ext Sym2.eq_swap
    rw [he]
    exact (K _).symm _ _

omit [Fintype V] in
theorem colored_eval (K : Edge G → SymmetricKernel Ω) (e : Edge G) (x : V → Ω) :
    (colored K).edge e x = K e (x e.src) (x e.dst) := by
  change K ⟨s(e.src,e.dst),e.adj⟩ _ _ = _
  rw [show (⟨s(e.src,e.dst),e.adj⟩ : Edge G) = e from Subtype.ext e.rep]

theorem colored_weight (K : Edge G → SymmetricKernel Ω) (x : V → Ω) :
    (colored K).weight x = ∏ e : Edge G, K e (x e.src) (x e.dst) := by
  rw [Factors.weight]
  simp only [colored_eval, show ∀ i a, (colored K).vertex i a = 1 from fun _ _ => rfl,
    prod_const_one,one_mul]

variable [MeasurableSpace Ω] {μ : Measure Ω} {K : Edge G → SymmetricKernel Ω}

structure Test (μ : Measure Ω) (A : SymmetricKernel Ω) : Prop where
  nonneg : ∀ a b, 0 ≤ A a b
  meas : AEStronglyMeasurable (fun z : Ω × Ω => A z.1 z.2) (μ.prod μ)
  bound : ∃ B, ∀ a b, A a b ≤ B

def mixed (μ : Measure Ω) (K : Edge G → SymmetricKernel Ω) :=
  (colored K).integral (fun _ => μ)

omit [Fintype V] in
theorem colored_ok (h : ∀ e, Test μ (K e)) :
    (colored K).Admissible (fun _ => μ) :=
  ⟨⟨fun _ _ => zero_le_one, fun i j a => (h ⟨s(i,j),a⟩).nonneg⟩,
    fun _ => aestronglyMeasurable_const, fun i j a => (h ⟨s(i,j),a⟩).meas,
    fun _ => ⟨1,fun _ => le_rfl⟩,fun i j a => (h ⟨s(i,j),a⟩).bound⟩

omit [Fintype V] in
theorem pull_ok (h : ∀ e, Test μ (K e)) (φ : G →g G) :
    ((colored K).pull φ).Admissible (fun _ => μ) :=
  ⟨⟨fun _ _ => zero_le_one, fun i j a => (h ⟨s(φ i,φ j),φ.map_adj a⟩).nonneg⟩,
    fun _ => aestronglyMeasurable_const,fun i j a => (h ⟨s(φ i,φ j),φ.map_adj a⟩).meas,
    fun _ => ⟨1,fun _ => le_rfl⟩,fun i j a => (h ⟨s(φ i,φ j),φ.map_adj a⟩).bound⟩

theorem monochrome (G : SimpleGraph V) (μ : Measure Ω) (A : SymmetricKernel Ω) :
    mixed (G := G) μ (fun _ => A) = kernelDensity G μ A := by
  unfold mixed Factors.integral kernelDensity
  congr 1
  funext x
  rw [colored_weight,Finset.prod_subtype (p := fun e => e ∈ G.edgeSet) G.edgeFinset
      (fun _ => SimpleGraph.mem_edgeFinset) (A.edgeValue x)]
  exact Finset.prod_congr rfl fun e _ => by rw [← Edge.rep e, SymmetricKernel.edgeValue_mk]

theorem test_density (G : SimpleGraph V) {A : SymmetricKernel Ω} (h : Test μ A) :
    0 ≤ kernelDensity G μ A := by
  rw [← monochrome]
  exact integral_nonneg fun x => (colored_ok (G := G) (K := fun _ => A) (fun _ => h)).nonneg.weight x

end Collapse

#print axioms Collapse.monochrome
#print axioms Collapse.test_density
end
end EntropyTransport
