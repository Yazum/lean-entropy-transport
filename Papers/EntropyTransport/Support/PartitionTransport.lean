import Papers.EntropyTransport.Support.BlockMaximum
import Papers.EntropyTransport.Support.Separation

open scoped Classical
open ETBase

namespace ETCore
noncomputable section

variable {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}
variable {X Y : V → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] {c : ℝ}

theorem Factors.logGap_tensor {A : Factors G X} {B : Factors G Y}
    (ha : A.Positive) (hb : B.Positive) (μ : ∀ i, Law (X i)) (ν : ∀ i, Law (Y i)) :
    (A.tensor B).logGap (F := F) (fun i => (μ i).tensor (ν i)) c =
      A.logGap μ c + B.logGap ν c := by
  funext φ
  have hs := (A.pull φ).tensor_partition (B.pull φ) (fun u => μ (φ u)) (fun u => ν (φ u))
  simp only [Pi.add_apply, logGap, tensor_partition]
  rw [show ((A.tensor B).pull φ).partition (fun u => (μ (φ u)).tensor (ν (φ u))) = _ from hs,
    Real.log_mul ((ha.pull φ).partition _).ne' ((hb.pull φ).partition _).ne',
    Real.log_mul (ha.partition μ).ne' (hb.partition ν).ne']
  ring

def gaps (F : SimpleGraph U) (G : SimpleGraph V) (c : ℝ) : AddSubmonoid ((F →g G) → ℝ) where
  carrier := {x | x = 0 ∨ ∃ (X : V → Type) (s : ∀ i, Fintype (X i)),
    letI := s
    ∃ (μ : ∀ i, Law (X i)) (A : Factors G X), A.Test ∧ x = A.logGap μ c}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx hy
    rcases hx with rfl | ⟨X, s, μ, A, ha, rfl⟩
    · rwa [zero_add]
    rcases hy with rfl | ⟨Y, t, ν, B, hb, rfl⟩
    · rw [add_zero]
      exact Or.inr ⟨X, s, μ, A, ha, rfl⟩
    exact Or.inr ⟨fun i => X i × Y i, fun _ => inferInstance,
      fun i => (μ i).tensor (ν i), A.tensor B, ha.tensor hb,
      (Factors.logGap_tensor ha.pos hb.pos μ ν).symm⟩

def PartitionTransport (w : Law (F →g G)) (c : ℝ) : Prop :=
  ∀ (X : V → Type) [∀ i, Fintype (X i)] (μ : ∀ i, Law (X i))
    (A : Factors G X), A.Test →
      c * Real.log (A.partition μ) ≤
        w.expect (fun φ => Real.log ((A.pull φ).partition (fun u => μ (φ u))))

theorem partitionTransport_iff {w : Law (F →g G)} :
    PartitionTransport w c ↔ ∀ x ∈ gaps F G c, 0 ≤ w.expect x := by
  constructor
  · intro h x hx
    rcases hx with rfl | ⟨X, s, μ, A, ha, rfl⟩
    · exact (w.expect_const 0).symm.le
    · unfold Factors.logGap
      rw [Law.expect_sub, Law.expect_const]
      exact sub_nonneg.mpr (h X μ A ha)
  · intro h X s μ A ha
    have hx := h (A.logGap μ c) (Or.inr ⟨X, s, μ, A, ha, rfl⟩)
    unfold Factors.logGap at hx
    rwa [Law.expect_sub, Law.expect_const, sub_nonneg] at hx

theorem Compares.transport [Nonempty V] (h : Compares F G c) (hc : 0 ≤ c) :
    ∃ w : Law (F →g G), PartitionTransport w c := by
  have hmax : ∀ x ∈ gaps F G c, ∃ φ, 0 ≤ x φ := by
    rintro x (rfl | ⟨X, s, μ, A, ha, rfl⟩)
    · exact ⟨h.nonempty.some, le_rfl⟩
    · exact h.partition_max hc μ ha
  obtain ⟨w, hw⟩ := common_law _ hmax
  exact ⟨w, partitionTransport_iff.mpr hw⟩

def feasible (F : SimpleGraph U) (G : SimpleGraph V) (c : ℝ) : Set ((F →g G) → ℝ) :=
  stdSimplex ℝ (F →g G) ∩ ⋂ x ∈ gaps F G c, {w | 0 ≤ ∑ i, w i * x i}

theorem mem_feasible (w : Law (F →g G)) :
    w.val ∈ feasible F G c ↔ PartitionTransport w c := by
  rw [partitionTransport_iff, feasible, Set.mem_inter_iff, and_iff_right w.property]
  simp only [Set.mem_iInter, Set.mem_setOf_eq, Law.expect, finiteExpectation]

theorem feasible_closed (F : SimpleGraph U) (G : SimpleGraph V) (c : ℝ) :
    IsClosed (feasible F G c) :=
  (isClosed_stdSimplex ℝ _).inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul continuous_const))

theorem feasible_convex (F : SimpleGraph U) (G : SimpleGraph V) (c : ℝ) :
    Convex ℝ (feasible F G c) := by
  refine (convex_stdSimplex ℝ _).inter (convex_iInter fun x => convex_iInter fun _ => ?_)
  intro w hw v hv a b ha hb _
  change 0 ≤ ∑ i, (a • w + b • v) i * x i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_nonneg (mul_nonneg ha hw) (mul_nonneg hb hv)

end
end ETCore
