import Papers.EntropyTransport.Support.PartitionTransport
import Papers.EntropyTransport.Support.PositiveSupport

open scoped Classical Topology
open Filter ETBase

namespace ETCore
noncomputable section

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V} {X : V → Type}

namespace Factors

def regularize (A : Factors G X) (t : ℝ) : Factors G X where
  vertex i a := max (A.vertex i a) t
  kernel i j e a b := max (A.kernel i j e a b) t
  transpose i j e a b := by rw [A.transpose i j e a b]

variable {A : Factors G X} {t : ℝ}

theorem regularize_pos (A : Factors G X) (ht : 0 < t) : (A.regularize t).Positive :=
  ⟨fun _ _ => lt_max_of_lt_right ht, fun _ _ _ _ _ => lt_max_of_lt_right ht⟩

theorem regularize_bound (hb : A.Bounded) (ht : t ≤ 1) : (A.regularize t).Bounded :=
  ⟨fun i a => max_le (hb.1 i a) ht, fun i j e a b => max_le (hb.2 i j e a b) ht⟩

theorem regularize_test (ha : A.Plain) (hb : A.Bounded) (h0 : 0 < t) (h1 : t ≤ 1) :
    (A.regularize t).Test :=
  ⟨fun i a => (max_eq_left (h1.trans_eq (ha i a).symm)).trans (ha i a),
    A.regularize_pos h0, regularize_bound hb h1⟩

variable [Fintype V] [∀ i, Fintype (X i)]

theorem regularize_tendsto (ha : A.Nonnegative) (μ : ∀ i, Law (X i)) :
    Tendsto (fun t => (A.regularize t).partition μ) (𝓝[>] 0) (𝓝 (A.partition μ)) := by
  have hl (a : ℝ) (h : 0 ≤ a) : Tendsto (fun t => max a t) (𝓝[>] 0) (𝓝 a) := by
    simpa only [max_eq_left h] using (tendsto_const_nhds (x := a)).max
      (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  unfold partition Law.expect finiteExpectation
  refine tendsto_finsetSum _ fun x _ => tendsto_const_nhds.mul ?_
  unfold weight
  refine Tendsto.mul (tendsto_finsetProd _ fun i _ => hl _ (ha.1 i _)) ?_
  exact tendsto_finsetProd _ fun e _ => hl _ (ha.2 e.src e.dst e.adj _ _)

end Factors

variable [Fintype U] [Fintype V] {w : Law (F →g G)} {c : ℝ}

theorem partitionTransport_of_positive
    (h : ∀ (X : V → Type) [∀ i, Fintype (X i)] (μ : ∀ i, Law (X i)),
      (∀ i, (μ i).Positive) → ∀ A : Factors G X, A.Test →
        c * Real.log (A.partition μ) ≤
          w.expect (fun φ => Real.log ((A.pull φ).partition (fun u => μ (φ u))))) :
    PartitionTransport w c := by
  intro X _ μ A ha
  have hs := h _ (fun i => (μ i).restrict) (fun _ => Law.restrict_positive _) _
    (ha.restrict μ)
  rw [Factors.restrict_partition] at hs
  refine hs.trans_eq (w.expect_congr fun φ _ => ?_)
  exact congrArg Real.log ((A.pull φ).restrict_partition (fun u => μ (φ u)))

theorem PartitionTransport.nonnegative (h : PartitionTransport w c)
    [∀ i, Fintype (X i)] (μ : ∀ i, Law (X i)) {A : Factors G X}
    (ha : A.Plain) (h0 : A.Nonnegative) (h1 : A.Bounded) (hp : 0 < A.partition μ) :
    c * Real.log (A.partition μ) ≤
      w.expect (fun φ => Real.log ((A.pull φ).partition (fun u => μ (φ u)))) := by
  have ht (φ : F →g G) :
      Tendsto (fun t => Real.log (((A.regularize t).pull φ).partition (fun u => μ (φ u))))
        (𝓝[>] 0) (𝓝 (Real.log ((A.pull φ).partition (fun u => μ (φ u))))) :=
    (Factors.regularize_tendsto (h0.pull φ) (fun u => μ (φ u))).log
      (h0.partition_pos_pull hp φ).ne'
  refine le_of_tendsto_of_tendsto
    (((Factors.regularize_tendsto h0 μ).log hp.ne').const_mul c)
    (tendsto_finsetSum Finset.univ fun φ _ => (ht φ).const_mul (w.val φ)) ?_
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with t ht ht'
  exact h X μ _ (Factors.regularize_test ha h1 ht ht'.le)

end
end ETCore
