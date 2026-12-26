import Mathlib.Analysis.Convex.StdSimplex
import Papers.EntropyTransport.Support.ConditionalLawPowers
import Papers.EntropyTransport.Support.EmpiricalApproximation
import Papers.EntropyTransport.Support.ExternalCopyEntropy

open scoped Classical
open ETBase

namespace ETCore

noncomputable section

abbrev Law (Ω : Type*) [Fintype Ω] := ↥(stdSimplex ℝ Ω)

namespace Law

variable {Ω Y Z : Type*} [Fintype Ω] [Fintype Y] [Fintype Z]

theorem nonneg (p : Law Ω) : ∀ x, 0 ≤ p.val x := p.property.1

@[simp] theorem mass (p : Law Ω) : ∑ x, p.val x = 1 := p.property.2

theorem exists_pos (p : Law Ω) : ∃ x, 0 < p.val x := by
  obtain ⟨x, _, hx⟩ := (Finset.sum_pos_iff_of_nonneg
    (s := Finset.univ) (fun x _ => p.nonneg x)).mp (by rw [p.mass]; norm_num)
  exact ⟨x, hx⟩

def Positive (p : Law Ω) : Prop := ∀ x, 0 < p.val x

def Supported (p q : Law Ω) : Prop := ∀ x, q.val x = 0 → p.val x = 0

theorem Positive.supports {q : Law Ω} (hq : q.Positive) (p : Law Ω) :
    p.Supported q := fun x hx => ((hq x).ne' hx).elim

def push (p : Law Ω) (f : Ω → Y) : Law Y :=
  ⟨finitePushforward p.val f, finitePushforward_nonneg p.nonneg f,
    (sum_finitePushforward _ _).trans p.mass⟩

theorem continuous_push (f : Ω → Y) : Continuous (fun p : Law Ω => p.push f) :=
  ((continuous_finitePushforward_weights f).comp continuous_subtype_val).subtype_mk _

@[simp] theorem push_id (p : Law Ω) : p.push id = p := by
  apply Subtype.ext
  funext x
  exact finitePushforward_injective_apply _ id Function.injective_id x

theorem push_push (p : Law Ω) (f : Ω → Y) (g : Y → Z) :
    (p.push f).push g = p.push (g ∘ f) :=
  Subtype.ext (finitePushforward_comp _ _ _)

theorem push_apply_pos_iff (p : Law Ω) (f : Ω → Y) (y : Y) :
    0 < (p.push f).val y ↔ ∃ x, f x = y ∧ 0 < p.val x :=
  finitePushforward_pos_iff p.nonneg f y

def expect (p : Law Ω) (f : Ω → ℝ) : ℝ := finiteExpectation p.val f

theorem expect_push (p : Law Ω) (f : Ω → Y) (g : Y → ℝ) :
    (p.push f).expect g = p.expect (g ∘ f) := finitePushforward_expectation _ _ _

def entropy (p : Law Ω) : ℝ := finiteEntropy p.val

theorem continuous_entropy : Continuous (entropy : Law Ω → ℝ) :=
  continuous_finiteEntropy.comp continuous_subtype_val

theorem entropy_push_injective (p : Law Ω) {f : Ω → Y} (hf : Function.Injective f) :
    (p.push f).entropy = p.entropy := finiteEntropy_pushforward_inj _ f hf

def cond (p : Law Ω) (f : Ω → Z) (g : Ω → Y) (y : Y) : Z → ℝ :=
  finitePushforward (conditionalWeight p.val g y) f

theorem joint_eq_mul_cond (p : Law Ω) (f : Ω → Z) (g : Ω → Y) (y : Y) (z : Z) :
    (p.push (fun x => (f x, g x))).val (z, y) = (p.push g).val y * p.cond f g y z :=
  finitePushforward_joint_eq p.nonneg _ _ _ _

def given (p : Law Ω) (f : Ω → Z) (g : Ω → Y) (y : Y)
    (hy : (p.push g).val y ≠ 0) : Law Z :=
  ⟨p.cond f g y, finitePushforward_nonneg (conditionalWeight_nonneg p.nonneg g y) f,
    (sum_finitePushforward _ _).trans (conditionalWeight_sum g y hy)⟩

theorem entropy_chain (p : Law Ω) (f : Ω → Z) (g : Ω → Y) :
    (p.push (fun x => (f x, g x))).entropy =
      (p.push g).entropy + ∑ y, (p.push g).val y * finiteEntropy (p.cond f g y) :=
  finiteEntropy_pair_chain p.nonneg f g

end Law
end
end ETCore
