import Papers.EntropyTransport.Support.Geometric

open scoped Classical
open ETBase

namespace ETCore
noncomputable section

theorem prod_fibers_rpow {I S T : Type} [Fintype I] [Fintype S] [Fintype T] [DecidableEq T]
    (f : I → S → T) (b : I → S → ℝ) (r : I → ℝ) (hb : ∀ i s, 0 ≤ b i s) :
    (∏ t, ∏ i, ∏ s, if f i s = t then b i s ^ r i else 1) =
      ∏ i, (∏ s, b i s) ^ r i := by
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_comm, ← Real.finsetProd_rpow _ _ (fun s _ => hb i s)]
  exact Finset.prod_congr rfl fun s _ => Fintype.prod_ite_eq (f i s) (fun _ => b i s ^ r i)

variable {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}
variable {X : V → Type} {w : Law (F →g G)}

namespace Decoration

variable (D : Decoration w X) (c : ℝ) (x₀ : ∀ i, X i)

theorem vertex_product (hn : ∀ φ, (D φ).Nonnegative) (x : ∀ i, X i) :
    (∏ i, (D.target c x₀).vertex i (x i)) =
      ∏ φ : w.Atoms, (∏ u, (D φ).vertex u (x (φ.val u))) ^ (w.val φ.val / c) := by
  simp_rw [target_vertex]
  exact prod_fibers_rpow (fun (φ : w.Atoms) u => φ.val u)
    (fun φ u => (D φ).vertex u (x (φ.val u))) _ (fun φ u => (hn φ).1 u _)

theorem edge_product (hn : ∀ φ, (D φ).Nonnegative) (x : ∀ i, X i) :
    (∏ b, (D.target c x₀).edge b x) =
      ∏ φ : w.Atoms, (∏ e, (D φ).edge e (fun u => x (φ.val u))) ^ (w.val φ.val / c) := by
  simp_rw [target_edge]
  exact prod_fibers_rpow (fun φ : w.Atoms => Edge.image φ.val)
    (fun φ e => (D φ).edge e (fun u => x (φ.val u))) _
    (fun φ e => (hn φ).2 _ _ e.adj _ _)

theorem target_weight (hn : ∀ φ, (D φ).Nonnegative) (x : ∀ i, X i) :
    (D.target c x₀).weight x =
      ∏ φ : w.Atoms, (D φ).weight (fun u => x (φ.val u)) ^ (w.val φ.val / c) := by
  rw [Factors.weight, vertex_product D c x₀ hn, edge_product D c x₀ hn, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun φ _ => ?_
  exact (Real.mul_rpow (Finset.prod_nonneg fun i _ => (hn φ).1 i _)
    (Finset.prod_nonneg fun e _ => (hn φ).2 _ _ e.adj _ _)).symm

end Decoration

theorem Law.expect_comm {S T : Type} [Fintype S] [Fintype T]
    (p : Law S) (q : Law T) (f : S → T → ℝ) :
    p.expect (fun s => q.expect (f s)) = q.expect (fun t => p.expect (fun s => f s t)) := by
  simp only [expect, finiteExpectation, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Law.log_geometric {I : Type} [Fintype I] (p : Law I) {c : ℝ} (hc : c ≠ 0)
    (f : p.Atoms → ℝ) (hf : ∀ i, 0 < f i) :
    c * Real.log (∏ i, f i ^ (p.val i.val / c)) = p.restrict.expect (fun i => Real.log (f i)) := by
  rw [Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (hf i) _).ne'), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_rpow (hf i), ← mul_assoc, mul_div_cancel₀ _ hc]
  rfl

namespace Decoration

variable {D : Decoration w X} {c : ℝ} [∀ i, Fintype (X i)]

theorem energy_balance (hc : c ≠ 0) (x₀ : ∀ i, X i) (h : ∀ φ, (D φ).Positive)
    (p : Joint X) :
    c * (D.target c x₀).logEnergy p =
      w.restrict.expect (fun φ => (D φ).logEnergy (p.pull φ.val)) := by
  rw [Factors.logEnergy, ← Law.expect_const_mul]
  have hE (x : ∀ i, X i) : c * Real.log ((D.target c x₀).weight x) =
      w.restrict.expect (fun φ => Real.log ((D φ).weight (fun u => x (φ.val u)))) := by
    rw [target_weight D c x₀ (fun φ => (h φ).nonnegative)]
    exact w.log_geometric hc _ (fun φ => (h φ).weight _)
  simp_rw [hE]
  rw [Law.expect_comm p w.restrict (fun x φ =>
    Real.log ((D φ).weight (fun u => x (φ.val u))))]
  apply w.restrict.expect_congr
  intro φ _
  exact (p.expect_push (fun x u => x (φ.val u))
    (fun y => Real.log ((D φ).weight y))).symm

end Decoration
end
end ETCore
