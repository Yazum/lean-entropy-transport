import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators Classical

namespace ETKernel

structure SymmetricKernel (Ω : Type*) where
  val : Ω → Ω → ℝ
  symm : ∀ x y, val x y = val y x

instance {Ω : Type*} : CoeFun (SymmetricKernel Ω) (fun _ => Ω → Ω → ℝ) :=
  ⟨SymmetricKernel.val⟩

namespace SymmetricKernel

variable {Ω V : Type*}

def edgeValue (K : SymmetricKernel Ω) (x : V → Ω) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => K (x u) (x v), fun u v => K.symm (x u) (x v)⟩

@[simp] theorem edgeValue_mk (K : SymmetricKernel Ω) (x : V → Ω) (u v : V) :
    K.edgeValue x s(u, v) = K (x u) (x v) := rfl

theorem edgeValue_nonneg (K : SymmetricKernel Ω) (hK : ∀ x y, 0 ≤ K x y)
    (x : V → Ω) (e : Sym2 V) : 0 ≤ K.edgeValue x e := by
  induction e using Sym2.inductionOn with
  | hf u v => exact hK (x u) (x v)

def const (c : ℝ) : SymmetricKernel Ω := ⟨fun _ _ => c, fun _ _ => rfl⟩

@[simp] theorem const_apply (c : ℝ) (x y : Ω) : const c x y = c := rfl

@[simp] theorem edgeValue_const (c : ℝ) (x : V → Ω) (e : Sym2 V) :
    (const c).edgeValue x e = c := by
  induction e using Sym2.inductionOn with
  | hf u v => rfl

def scale (c : ℝ) (K : SymmetricKernel Ω) : SymmetricKernel Ω :=
  ⟨fun x y => c * K x y, fun x y => congrArg (c * ·) (K.symm x y)⟩

@[simp] theorem edgeValue_scale (c : ℝ) (K : SymmetricKernel Ω)
    (x : V → Ω) (e : Sym2 V) :
    (K.scale c).edgeValue x e = c * K.edgeValue x e := by
  induction e using Sym2.inductionOn with
  | hf u v => rfl

end SymmetricKernel

structure FiniteProbability (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

namespace FiniteProbability

variable {Ω V : Type*} [Fintype Ω]

def assignmentMass [Fintype V] (μ : FiniteProbability Ω) (x : V → Ω) : ℝ :=
  ∏ v, μ.weight (x v)

theorem assignmentMass_nonneg [Fintype V] (μ : FiniteProbability Ω) (x : V → Ω) :
    0 ≤ μ.assignmentMass x :=
  Finset.prod_nonneg fun _ _ => μ.nonneg _

@[simp] theorem sum_assignmentMass [Fintype V] (μ : FiniteProbability Ω) :
    ∑ x : V → Ω, μ.assignmentMass x = 1 := by
  unfold assignmentMass
  rw [← Fintype.prod_sum]
  simp [μ.total]

end FiniteProbability

section Density

variable {Ω V : Type*} [Fintype Ω] [Fintype V]

noncomputable def finiteDensity (H : SimpleGraph V) (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) : ℝ := by
  classical
  exact ∑ x : V → Ω, μ.assignmentMass x * ∏ e ∈ H.edgeFinset, K.edgeValue x e

theorem finiteDensity_nonneg (H : SimpleGraph V) (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) (hK : ∀ x y, 0 ≤ K x y) : 0 ≤ finiteDensity H μ K := by
  classical
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (μ.assignmentMass_nonneg x)
    (Finset.prod_nonneg fun e _ => K.edgeValue_nonneg hK x e)

@[simp] theorem finiteDensity_const (H : SimpleGraph V) (μ : FiniteProbability Ω) (c : ℝ) :
    finiteDensity H μ (SymmetricKernel.const c) = c ^ H.edgeSet.ncard := by
  classical
  simp only [finiteDensity, SymmetricKernel.edgeValue_const, Finset.prod_const]
  rw [← Finset.sum_mul, μ.sum_assignmentMass, one_mul]
  exact congrArg (c ^ ·) (Set.ncard_eq_toFinset_card' H.edgeSet).symm

end Density

end ETKernel
