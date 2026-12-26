import Papers.EntropyTransport.Support.Regularization
import Papers.EntropyTransport.Support.Loads

open scoped Classical
open ETBase

namespace ETCore
noncomputable section

variable {U V : Type} {G : SimpleGraph V} {F : SimpleGraph U}

namespace Factors

def edgePenalty (G : SimpleGraph V) (g : Edge G → ℝ) : Factors G (fun _ => Unit) where
  vertex _ _ := 1
  kernel i j e _ _ := Real.exp (-g ⟨s(i,j), e⟩)
  transpose i j e _ _ := by
    rw [show (⟨s(i,j), e⟩ : Edge G) = ⟨s(j,i), e.symm⟩ from Subtype.ext Sym2.eq_swap]

theorem edgePenalty_test {g : Edge G → ℝ} (hg : ∀ e, 0 ≤ g e) :
    (edgePenalty G g).Test :=
  ⟨fun _ _ => rfl, ⟨fun _ _ => one_pos, fun _ _ _ _ _ => Real.exp_pos _⟩,
    ⟨fun _ _ => le_rfl, fun _ _ _ _ _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hg _))⟩⟩

theorem edgePenalty_edge (g : Edge G → ℝ) (e : Edge G) (x : V → Unit) :
    (edgePenalty G g).edge e x = Real.exp (-g e) := by
  change Real.exp (-g ⟨_, e.adj⟩) = _
  rw [show (⟨_, e.adj⟩ : Edge G) = e from Subtype.ext e.rep]

theorem edgePenalty_log [Fintype V] (g : Edge G → ℝ) :
    Real.log ((edgePenalty G g).partition (fun _ => Law.uniform Unit)) = -∑ e, g e := by
  have he : (edgePenalty G g).weight = fun _ => Real.exp (-∑ e, g e) := by
    funext x
    rw [weight, show (∏ i, (edgePenalty G g).vertex i (x i)) = 1 from
      Finset.prod_eq_one (fun _ _ => rfl), one_mul, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl fun e _ => edgePenalty_edge g e x
  rw [partition, he, Law.expect_const, Real.log_exp]

def siteEvent (P : V → Prop) (i : V) (a : Bool) : Prop := P i → a = true

def siteTest (G : SimpleGraph V) (P : V → Prop) : Factors G (fun _ => Bool) where
  vertex _ _ := 1
  kernel i j _ a b := if siteEvent P i a ∧ siteEvent P j b then 1 else 0
  transpose _ _ _ _ _ := by simp only [and_comm]

theorem siteTest_bounds (G : SimpleGraph V) (P : V → Prop) :
    (siteTest G P).Nonnegative ∧ (siteTest G P).Bounded := by
  refine ⟨⟨fun _ _ => zero_le_one, ?_⟩, fun _ _ => le_rfl, ?_⟩ <;>
    intro i j e a b <;> simp only [siteTest] <;> split <;> simp

variable [Fintype V]

theorem siteTest_weight (P : V → Prop) (hG : ∀ i, ∃ j, G.Adj i j) (x : V → Bool) :
    (siteTest G P).weight x = ∏ i, if siteEvent P i (x i) then 1 else 0 := by
  rw [weight, show (∏ i, (siteTest G P).vertex i (x i)) = 1 from
    Finset.prod_eq_one (fun _ _ => rfl), one_mul]
  by_cases h : ∀ i, siteEvent P i (x i)
  · rw [Finset.prod_eq_one (f := fun i => if siteEvent P i (x i) then (1 : ℝ) else 0)
      (fun i _ => if_pos (h i))]
    exact Finset.prod_eq_one fun _ _ => if_pos ⟨h _, h _⟩
  · push Not at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨j, hij⟩ := hG i
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)]
    let e : Edge G := ⟨s(i,j), hij⟩
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    rw [edge_eq _ _ e hij rfl]
    exact if_neg fun he => hi he.1

theorem siteTest_partition (P : V → Prop) (hG : ∀ i, ∃ j, G.Adj i j) :
    (siteTest G P).partition (fun _ => Law.uniform Bool) =
      ∏ i, if P i then (1/2 : ℝ) else 1 := by
  let f (i : V) (a : Bool) := if siteEvent P i a then (1 : ℝ) else 0
  rw [partition, show (siteTest G P).weight = (fun x => ∏ i, f i (x i)) from
    funext (siteTest_weight P hG), Law.expect_independent_prod (fun _ => Law.uniform Bool) f]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : P i <;>
    norm_num [f, siteEvent, hi, Law.expect, finiteExpectation, Law.uniform, uniformFiniteWeight,
      Fintype.sum_bool]

theorem siteTest_pos (P : V → Prop) (hG : ∀ i, ∃ j, G.Adj i j) :
    0 < (siteTest G P).partition (fun _ => Law.uniform Bool) := by
  rw [siteTest_partition P hG]
  exact Finset.prod_pos fun _ _ => by split <;> norm_num

theorem siteTest_log (P : V → Prop) (hG : ∀ i, ∃ j, G.Adj i j) :
    Real.log ((siteTest G P).partition (fun _ => Law.uniform Bool)) =
      (∑ i, if P i then (1 : ℝ) else 0) * Real.log (1/2) := by
  rw [siteTest_partition P hG, Real.log_prod (fun _ _ => by split <;> norm_num), Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by split <;> simp

end Factors

open Factors

variable [Fintype U] [Fintype V] {w : Law (F →g G)} {c : ℝ}

theorem PartitionTransport.edge_load (h : PartitionTransport w c) (b : Edge G) :
    edgeLoad w b ≤ c := by
  let g : Edge G → ℝ := fun e => if e = b then 1 else 0
  have ht := edgePenalty_test (G := G) (g := g) (fun _ => by simp [g]; split <;> simp)
  have hi := h _ (fun _ => Law.uniform Unit) _ ht
  have he (φ : F →g G) : (edgePenalty G g).pull φ =
      edgePenalty F (fun e => g (Edge.image φ e)) := rfl
  simp_rw [he, edgePenalty_log] at hi
  have hh : ∑ e, g e = 1 := by simp [g]
  rw [hh, mul_neg, mul_one] at hi
  have hn (f : (F →g G) → ℝ) : w.expect (fun φ => -f φ) = -w.expect f := by
    simp only [Law.expect, finiteExpectation, mul_neg, Finset.sum_neg_distrib]
  rw [hn, neg_le_neg_iff] at hi
  refine le_trans (le_of_eq ?_) hi
  unfold edgeLoad Law.load
  apply w.expect_congr
  intro φ _
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : Edge.image φ e = b <;> simp [g, h]

theorem PartitionTransport.vertex_load (h : PartitionTransport w c)
    (hF : ∀ i, ∃ j, F.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j) (v : V) :
    vertexLoad w v ≤ c := by
  let P := fun i => i = v
  obtain ⟨h0, h1⟩ := siteTest_bounds G P
  have hi := h.nonnegative (fun _ => Law.uniform Bool) (fun _ _ => rfl)
    h0 h1 (siteTest_pos P hG)
  have he (φ : F →g G) : (siteTest G P).pull φ = siteTest F (fun u => P (φ u)) := rfl
  simp_rw [he, siteTest_log _ hF, siteTest_log _ hG] at hi
  have hh : (∑ i, if P i then (1 : ℝ) else 0) = 1 := by simp [P]
  rw [hh, one_mul, Law.expect_mul] at hi
  by_contra! hlt
  exact (mul_lt_mul_of_neg_right hlt (Real.log_neg (by norm_num : (0 : ℝ) < 1/2)
    (by norm_num))).not_ge hi

end
end ETCore
