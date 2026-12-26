import Papers.EntropyTransport.Support.Law
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecificLimits.Basic

open scoped Topology Classical
open Filter

namespace ETCore
noncomputable section

variable {I : Type} (S : AddSubmonoid (I → ℝ))

def divided : AddSubmonoid (I → ℝ) where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ n • x ∈ S}
  zero_mem' := ⟨1, one_pos, by simp⟩
  add_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨m*n, Nat.mul_pos hm hn, ?_⟩
    rw [smul_add, mul_smul, mul_comm m n, mul_smul, smul_comm m n x, smul_comm n m y]
    exact S.add_mem (S.nsmul_mem hx n) (S.nsmul_mem hy m)

theorem le_divided : S ≤ divided S :=
  fun _ hx => ⟨1, one_pos, by rwa [one_smul]⟩

theorem divided_smul {x : I → ℝ} (hx : x ∈ divided S) {a : ℝ} (ha : 0 ≤ a) :
    a • x ∈ (divided S).topologicalClosure := by
  have h := ((tendsto_nat_floor_mul_div_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).smul_const x
  apply mem_closure_of_tendsto h
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  obtain ⟨m, hm, hx⟩ := hx
  refine ⟨m*n, Nat.mul_pos hm hn, ?_⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (m*n) • (((⌊a * (n : ℝ)⌋₊ : ℝ) / n) • x) ∈ S
  rw [mul_smul, ← Nat.cast_smul_eq_nsmul ℝ n, smul_smul, mul_div_cancel₀ _ hn',
    Nat.cast_smul_eq_nsmul, smul_comm]
  exact S.nsmul_mem hx _

theorem divided_closure_convex : Convex ℝ (↑(divided S).topologicalClosure : Set (I → ℝ)) := by
  have hs {x : I → ℝ} (hx : x ∈ (divided S).topologicalClosure) {a : ℝ} (ha : 0 ≤ a) :
      a • x ∈ (divided S).topologicalClosure := by
    have h : Set.MapsTo (fun y => a • y) (divided S)
        (↑(divided S).topologicalClosure : Set (I → ℝ)) :=
      fun _ hy => divided_smul S hy ha
    have h' := h.closure (continuous_const.smul continuous_id)
    rw [(divided S).isClosed_topologicalClosure.closure_eq] at h'
    exact h' hx
  intro x hx y hy a b ha hb _
  exact (divided S).topologicalClosure.add_mem (hs hx ha) (hs hy hb)

variable [Fintype I]

theorem common_law (h : ∀ x ∈ S, ∃ i, 0 ≤ x i) :
    ∃ w : Law I, ∀ x ∈ S, 0 ≤ w.expect x := by
  let O : Set (I → ℝ) := ⋂ i, {x | x i < 0}
  have ho : IsOpen O := isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_apply i) continuous_const
  have hc : Convex ℝ O := convex_iInter fun i =>
    (convex_Iio (𝕜 := ℝ) (0 : ℝ)).linear_preimage
      (LinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i)
  have hd : Disjoint O (↑(divided S).topologicalClosure : Set (I → ℝ)) := by
    have hs : (↑(divided S) : Set (I → ℝ)) ⊆ Oᶜ := by
      rintro x ⟨n, hn, hx⟩ hx'
      obtain ⟨i, hi⟩ := h _ hx
      have hxi : x i < 0 := Set.mem_iInter.mp hx' i
      rw [Pi.smul_apply, nsmul_eq_mul] at hi
      exact (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hn) hxi).not_ge hi
    exact Set.disjoint_left.mpr fun _ hx hy => (closure_minimal hs ho.isClosed_compl hy) hx
  obtain ⟨f, u, hf, hS⟩ := geometric_hahn_banach_open hc ho (divided_closure_convex S) hd
  have hf' (x : I → ℝ) (hx : ∀ i, x i ≤ 0) : f x ≤ u := by
    have ht : Tendsto (fun t : ℝ => f (fun i => x i + t)) (𝓝[<] 0) (𝓝 (f x)) := by
      simpa only [add_zero] using (f.continuous.tendsto _).comp
        (tendsto_pi_nhds.mpr (fun i => tendsto_const_nhds.add
          (show Tendsto (fun t : ℝ => t) (𝓝[<] 0) (𝓝 0) from nhdsWithin_le_nhds))
          : Tendsto (fun t : ℝ => fun i => x i + t) (𝓝[<] 0) (𝓝 (fun i => x i + 0)))
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact (hf _ (Set.mem_iInter.mpr fun i => add_neg_of_nonpos_of_neg (hx i) ht')).le
  have hu : u = 0 := by
    have h1 := hS 0 (divided S).topologicalClosure.zero_mem
    have h2 := hf' 0 (fun _ => le_rfl)
    rw [map_zero] at h1 h2
    exact le_antisymm h1 h2
  subst u
  let e (i : I) := fun j : I => if i = j then (1 : ℝ) else 0
  have he (i : I) : 0 ≤ f (e i) := by
    have hn := hf' (-(e i)) (fun j => by simp [e]; split <;> simp)
    rwa [map_neg, neg_nonpos] at hn
  have hre (x : I → ℝ) : f x = ∑ i, f (e i) * x i := by
    calc
      _ = f (∑ i, x i • e i) := congrArg f (pi_eq_sum_univ x)
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  have hp : 0 < ∑ i, f (e i) := by
    have hn := hf (fun _ => -1) (Set.mem_iInter.mpr fun _ => (neg_one_lt_zero : (-1 : ℝ) < 0))
    rw [hre] at hn
    simpa only [mul_neg, mul_one, Finset.sum_neg_distrib, neg_lt_zero] using hn
  refine ⟨⟨fun i => f (e i) / ∑ j, f (e j), fun i => div_nonneg (he i) hp.le, ?_⟩, ?_⟩
  · rw [← Finset.sum_div, div_self hp.ne']
  · intro x hx
    have hh := hS x ((divided S).le_topologicalClosure (le_divided S hx))
    change 0 ≤ ∑ i, f (e i) / (∑ j, f (e j)) * x i
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [← hre]
    exact div_nonneg hh hp.le

end
end ETCore
