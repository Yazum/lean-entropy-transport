import Papers.EntropyTransport.CollapseHolder
import Papers.EntropyTransport.Support.KernelScaling

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore MeasureTheory ETKernel
namespace Collapse
variable {V Ω : Type} [Fintype V] {G : SimpleGraph V}

def magnitude (K : SymmetricKernel Ω) : SymmetricKernel Ω :=
  ⟨fun a b => |K a b|, fun a b => congrArg abs (K.symm a b)⟩

def plus (K L : SymmetricKernel Ω) : SymmetricKernel Ω :=
  ⟨fun a b => K a b + L a b, fun a b => congrArg₂ (· + ·) (K.symm a b) (L.symm a b)⟩

variable [MeasurableSpace Ω] {μ : Measure Ω} {K L : SymmetricKernel Ω}

def root (G : SimpleGraph V) (μ : Measure Ω) (A : SymmetricKernel Ω) : ℝ :=
  (kernelDensity G μ A) ^ (1 / (Fintype.card (Edge G) : ℝ))

def gauge (G : SimpleGraph V) (μ : Measure Ω) (A : SymmetricKernel Ω) : ℝ :=
  root G μ (magnitude A)

def values (A : SymmetricKernel Ω) (z : Ω × Ω) := A z.1 z.2

structure Bounded (μ : Measure Ω) (A : SymmetricKernel Ω) : Prop where
  meas : AEStronglyMeasurable (values A) (μ.prod μ)
  bound : ∃ b, ∀ x y, |A x y| ≤ b

/-- Norm axioms on bounded symmetric kernels modulo equality almost everywhere. -/
structure Weak (G : SimpleGraph V) (μ : Measure Ω) : Prop where
  congr : ∀ {K L}, Bounded μ K → Bounded μ L → values K =ᵐ[μ.prod μ] values L →
    gauge G μ K = gauge G μ L
  nonneg : ∀ {K}, Bounded μ K → 0 ≤ gauge G μ K
  definite : ∀ {K}, Bounded μ K → (gauge G μ K = 0 ↔ values K =ᵐ[μ.prod μ] 0)
  scale : ∀ {K}, Bounded μ K → ∀ c : ℝ, gauge G μ (K.scale c) = |c| * gauge G μ K
  triangle : ∀ {K L}, Bounded μ K → Bounded μ L →
    gauge G μ (plus K L) ≤ gauge G μ K + gauge G μ L

theorem Bounded.test (h : Bounded μ K) : Test μ (magnitude K) :=
  ⟨fun _ _ => abs_nonneg _, h.meas.norm, h.bound⟩

theorem Test.bounded (h : Test μ K) : Bounded μ K := by
  obtain ⟨b,hb⟩ := h.bound
  exact ⟨h.meas,b,fun x y => (abs_of_nonneg (h.nonneg x y)).le.trans (hb x y)⟩

theorem Test.gauge_eq (h : Test μ K) (G : SimpleGraph V) : gauge G μ K = root G μ K := by
  have he : magnitude K = K := by
    cases K with
    | mk k hk =>
      have h0 : (fun a b => |k a b|) = k := funext fun a => funext fun b =>
        abs_of_nonneg (h.nonneg a b)
      exact (show ∀ (f g : Ω → Ω → ℝ) (hf : ∀ a b, f a b = f b a)
          (hg : ∀ a b, g a b = g b a), f = g → SymmetricKernel.mk f hf = SymmetricKernel.mk g hg
          from by rintro f _ _ _ rfl; rfl) _ _ _ _ h0
  rw [gauge,he]

theorem Bounded.add (h : Bounded μ K) (g : Bounded μ L) : Bounded μ (plus K L) := by
  obtain ⟨a,ha⟩ := h.bound
  obtain ⟨b,hb⟩ := g.bound
  exact ⟨h.meas.add g.meas,a+b,fun i j => (abs_add_le _ _).trans (add_le_add (ha i j) (hb i j))⟩

theorem root_nonneg (h : Test μ K) (G : SimpleGraph V) : 0 ≤ root G μ K :=
  Real.rpow_nonneg (test_density G h) _

theorem root_pow (e : Edge G) (h : Test μ K) :
    root G μ K ^ Fintype.card (Edge G) = kernelDensity G μ K := by
  haveI : Nonempty (Edge G) := ⟨e⟩
  rw [root,one_div,Real.rpow_inv_natCast_pow (test_density G h) Fintype.card_ne_zero]
end Collapse

#print axioms Collapse.root_pow
#print axioms Collapse.Test.gauge_eq
end
end EntropyTransport
