import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

open scoped BigOperators Classical

namespace ETBase

noncomputable section

variable {Ω Ξ I : Type*} [Fintype Ω] [Fintype Ξ]

def finiteEntropy (w : Ω → ℝ) : ℝ := ∑ x, Real.negMulLog (w x)

def finitePushforward (w : Ω → ℝ) (X : Ω → Ξ) (y : Ξ) : ℝ :=
  ∑ x, if X x = y then w x else 0

@[simp] theorem sum_finitePushforward (w : Ω → ℝ) (X : Ω → Ξ) :
    ∑ y, finitePushforward w X y = ∑ x, w x := by
  simp only [finitePushforward]
  rw [Finset.sum_comm]
  simp

omit [Fintype Ξ] in
theorem finitePushforward_nonneg {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → Ξ) (y : Ξ) : 0 ≤ finitePushforward w X y := by
  apply Finset.sum_nonneg
  intro x _
  split_ifs <;> simp_all

theorem probabilityWeight_le_one {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hwsum : ∑ x, w x = 1) (x : Ω) : w x ≤ 1 := by
  rw [← hwsum]
  exact Finset.single_le_sum (fun y _ => hw y) (Finset.mem_univ x)

theorem continuous_finiteEntropy : Continuous (finiteEntropy : (Ω → ℝ) → ℝ) := by
  unfold finiteEntropy
  fun_prop

theorem finiteEntropy_prod (w : Ω → ℝ) (v : Ξ → ℝ)
    (hwsum : ∑ x, w x = 1) (hvsum : ∑ y, v y = 1) :
    finiteEntropy (fun z : Ω × Ξ => w z.1 * v z.2) =
      finiteEntropy w + finiteEntropy v := by
  simp only [finiteEntropy, Fintype.sum_prod_type, Real.negMulLog_mul,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hwsum, hvsum,
    one_mul]

def restrictObservation {α : I → Type*} (X : Ω → ∀ i, α i)
    (A : Finset I) (x : Ω) : ∀ i : A, α i.1 := fun i => X x i.1

def marginalWeight {α : I → Type*} [∀ i, Fintype (α i)]
    (w : Ω → ℝ) (X : Ω → ∀ i, α i) (A : Finset I) :
    (∀ i : A, α i.1) → ℝ := finitePushforward w (restrictObservation X A)

def entropyVector {α : I → Type*} [∀ i, Fintype (α i)]
    (w : Ω → ℝ) (X : Ω → ∀ i, α i) (A : Finset I) : ℝ :=
  finiteEntropy (marginalWeight w X A)

@[simp] theorem sum_marginalWeight {α : I → Type*} [∀ i, Fintype (α i)]
    (w : Ω → ℝ) (X : Ω → ∀ i, α i) (A : Finset I) :
    ∑ y, marginalWeight w X A y = ∑ x, w x :=
  sum_finitePushforward w _

@[simp] theorem entropyVector_empty {α : I → Type*} [∀ i, Fintype (α i)]
    (w : Ω → ℝ) (hwsum : ∑ x, w x = 1) (X : Ω → ∀ i, α i) :
    entropyVector w X ∅ = 0 := by
  have hmass (y : ∀ i : (∅ : Finset I), α i.1) : marginalWeight w X ∅ y = 1 := by
    have hy : y = default := Subsingleton.elim _ _
    subst y
    simpa only [← sum_marginalWeight w X ∅, Fintype.sum_unique] using hwsum
  simp [entropyVector, finiteEntropy, hmass]

theorem finitePushforward_expectation (w : Ω → ℝ) (X : Ω → Ξ) (f : Ξ → ℝ) :
    ∑ y, finitePushforward w X y * f y = ∑ x, w x * f (X x) := by
  simp only [finitePushforward, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem finitePushforward_comp {Z : Type*} [Fintype Z]
    (w : Ω → ℝ) (X : Ω → Ξ) (Y : Ξ → Z) :
    finitePushforward (finitePushforward w X) Y = finitePushforward w (Y ∘ X) := by
  funext z
  calc
    _ = ∑ y, finitePushforward w X y * (if Y y = z then 1 else 0) := by
      simp only [finitePushforward, mul_ite, mul_one, mul_zero]
    _ = ∑ x, w x * (if Y (X x) = z then 1 else 0) :=
      finitePushforward_expectation w X _
    _ = _ := by
      simp only [finitePushforward, Function.comp_apply, mul_ite, mul_one, mul_zero]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : Y (X x) = z <;> simp [hx]

omit [Fintype Ξ] in
theorem le_finitePushforward {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → Ξ) (x : Ω) : w x ≤ finitePushforward w X (X x) := by
  calc
    w x = (if X x = X x then w x else 0) := by simp
    _ ≤ ∑ y, if X y = X x then w y else 0 :=
      Finset.single_le_sum (f := fun y => if X y = X x then w y else 0)
        (fun y _ => by dsimp only; split_ifs <;> simp_all) (Finset.mem_univ x)

theorem finiteEntropy_pushforward_le {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → Ξ) : finiteEntropy (finitePushforward w X) ≤ finiteEntropy w := by
  calc
    _ = ∑ y, finitePushforward w X y * (-Real.log (finitePushforward w X y)) := by
      simp only [finiteEntropy, Real.negMulLog, mul_neg, neg_mul]
    _ = ∑ x, w x * (-Real.log (finitePushforward w X (X x))) :=
      finitePushforward_expectation w X _
    _ ≤ ∑ x, Real.negMulLog (w x) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hzero : w x = 0
      · simp [hzero]
      have hpos : 0 < w x := lt_of_le_of_ne (hw x) (Ne.symm hzero)
      calc
        _ ≤ w x * (-Real.log (w x)) :=
          mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log hpos
            (le_finitePushforward hw X x))) (hw x)
        _ = _ := by simp only [Real.negMulLog, mul_neg, neg_mul]

end

end ETBase
