import Papers.EntropyTransport.Support.Factors

open scoped Classical
open ETBase

namespace ETCore
noncomputable section

variable {I U V : Type} [Fintype I] [Fintype U] [Fintype V]

namespace Law

theorem expect_mono (w : Law I) {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
    w.expect f ≤ w.expect g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (w.nonneg i)

theorem expect_mul (w : Law I) (f : I → ℝ) (b : ℝ) :
    w.expect (fun i => f i * b) = w.expect f * b := by
  simp only [expect, finiteExpectation, Finset.sum_mul, mul_assoc]

theorem expect_const_mul (w : Law I) (b : ℝ) (f : I → ℝ) :
    w.expect (fun i => b * f i) = b * w.expect f := by
  simp only [expect, finiteExpectation, Finset.mul_sum, mul_left_comm]

def load (w : Law I) (f : I → U → V) (v : V) : ℝ :=
  w.expect fun i => ∑ u, if f i u = v then (1 : ℝ) else 0

theorem load_sum (w : Law I) (f : I → U → V) (b : V → ℝ) :
    ∑ v, w.load f v * b v = w.expect (fun i => ∑ u, b (f i u)) := by
  simp only [load, ← expect_mul, ← expect_sum]
  apply w.expect_congr
  intro i _
  simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem load_total (w : Law I) (f : I → U → V) :
    ∑ v, w.load f v = Fintype.card U := by
  simpa only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, expect_const] using
    w.load_sum f (fun _ => 1)

theorem load_saturated (w : Law I) {f : I → U → V} {c : ℝ}
    (h : ∀ v, w.load f v ≤ c) (he : (Fintype.card U : ℝ) = c * Fintype.card V) :
    ∀ v, w.load f v = c := by
  have hs : ∑ v, w.load f v = ∑ _v : V, c := by
    rw [load_total, he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  exact fun v => (Finset.sum_eq_sum_iff_of_le (fun i _ => h i)).mp hs v (Finset.mem_univ _)

end Law

variable {F : SimpleGraph U} {G : SimpleGraph V}

def vertexLoad (w : Law (F →g G)) : V → ℝ := w.load (fun φ u => φ u)

def edgeLoad (w : Law (F →g G)) : Edge G → ℝ := w.load Edge.image

theorem vertexLoad_total (w : Law (F →g G)) :
    ∑ i, vertexLoad w i = Fintype.card U := w.load_total _

theorem edgeLoad_total (w : Law (F →g G)) :
    ∑ e, edgeLoad w e = Fintype.card (Edge F) := w.load_total _

theorem edgeLoad_balanced (w : Law (F →g G)) {c : ℝ} (hl : ∀ e, edgeLoad w e ≤ c)
    (he : (Fintype.card (Edge F) : ℝ) = c * Fintype.card (Edge G)) :
    ∀ e, edgeLoad w e = c := w.load_saturated (f := Edge.image) hl he

end
end ETCore
