import Papers.EntropyTransport.Support.TypeLimit
import Papers.EntropyTransport.Support.Factors

open scoped Classical Topology
open Filter ETBase

namespace ETCore
noncomputable section

variable {I J U V : Type*} {X : I → Type*}

def columns (X : I → Type*) (J : Type*) : (∀ i, J → X i) ≃ (J → ∀ i, X i) where
  toFun x j i := x i j
  invFun w i j := w j i
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype I] [Fintype J] [∀ i, Fintype (X i)]

theorem Law.iid_columns (μ : ∀ i, Law (X i)) (f : (J → ∀ i, X i) → ℝ) :
    (independent (fun i => (μ i).iid J)).expect (fun x => f (columns X J x)) =
      ((independent μ).iid J).expect f := by
  unfold expect finiteExpectation
  rw [← (columns X J).sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  change (∏ i, ∏ j, (μ i).val (x i j)) * f (columns X J x) =
    (∏ j, ∏ i, (μ i).val (x i j)) * f (columns X J x)
  rw [Finset.prod_comm]

theorem Law.l1_swap [Fintype U] [Fintype V] (p q : Law (U × V)) :
    (p.push Prod.swap).l1 (q.push Prod.swap) = p.l1 q := by
  apply le_antisymm (p.l1_push q Prod.swap)
  have h := (p.push Prod.swap).l1_push (q.push Prod.swap) Prod.swap
  rw [push_push, push_push, show (Prod.swap ∘ Prod.swap : U × V → U × V) = id from rfl,
    push_id, push_id] at h
  exact h

namespace EdgeTables

variable {G : SimpleGraph I} {β : EdgeTables G X} {μ : ∀ i, Law (X i)}

local instance (priority := high) typeFinEq (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

theorem Compatible.transpose_distance (h : β.Compatible) {i j : I} (e : G.Adj i j)
    [Nonempty J] (s : J → X i) (t : J → X j) :
    (empirical (fun k => (s k, t k))).l1 (β i j e) =
      (empirical (fun k => (t k, s k))).l1 (β j i e.symm) := by
  rw [← h.transpose e, ← Law.l1_swap (empirical (fun k => (s k, t k))) (β i j e),
    empirical_push]
  rfl

def typeFactors (β : EdgeTables G X) (h : β.Compatible) (n : ℕ) :
    Factors G (fun i => Fin (n+1) → X i) where
  vertex _ _ := 1
  kernel i j e s t :=
    if (empirical (fun k => (s k, t k))).l1 (β i j e) ≤ tolerance (n+1) then 1 else 0
  transpose _ _ e s t := by rw [h.transpose_distance e s t]

theorem typeFactors_bounds (h : β.Compatible) (n : ℕ) :
    (β.typeFactors h n).Nonnegative ∧
    ∀ i j (e : G.Adj i j) a b, (β.typeFactors h n).kernel i j e a b ≤ 1 := by
  refine ⟨⟨fun _ _ => zero_le_one, ?_⟩, ?_⟩ <;> intro i j e a b <;>
    simp only [typeFactors] <;> split_ifs <;> simp

theorem typeFactors_weight (h : β.Compatible) (n : ℕ) (x : ∀ i, Fin (n+1) → X i) :
    (β.typeFactors h n).weight x =
      if β.accepts (n+1) (empirical (columns X _ x)) then 1 else 0 := by
  have hpair (i j : I) :
      (empirical (columns X _ x)).pair i j = empirical (fun k => (x i k, x j k)) :=
    empirical_push (columns X (Fin (n+1)) x) (fun z => (z i, z j))
  rw [Factors.weight, show (∏ i, (β.typeFactors h n).vertex i (x i)) = 1 by
    exact Finset.prod_eq_one fun _ _ => rfl, one_mul]
  split_ifs with ha
  · apply Finset.prod_eq_one
    intro e _
    have he := ha _ _ e.adj
    rw [hpair] at he
    exact if_pos he
  · unfold accepts at ha
    push Not at ha
    obtain ⟨i, j, hij, ht⟩ := ha
    rw [hpair] at ht
    let e : Edge G := ⟨s(i,j), hij⟩
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    rw [Factors.edge_eq _ _ e hij rfl]
    exact if_neg (not_le.mpr ht)

def typePartition (β : EdgeTables G X) (h : β.Compatible) (μ : ∀ i, Law (X i)) (n : ℕ) : ℝ :=
  (β.typeFactors h n).partition (fun i => (μ i).iid (Fin (n+1)))

theorem typePartition_eq (h : β.Compatible) (μ : ∀ i, Law (X i)) (n : ℕ) :
    β.typePartition h μ n = β.columnMass μ n := by
  unfold typePartition Factors.partition columnMass acceptedMass
  rw [← Law.iid_columns]
  exact Law.expect_congr _ fun x _ => typeFactors_weight h n x

theorem Compatible.type_realization (h : β.Compatible) (hμ : ∀ i, (μ i).Positive) :
    (∀ᶠ n in atTop, 0 < β.typePartition h μ n) ∧
      Tendsto (fun n : ℕ => -Real.log (β.typePartition h μ n) / ((n+1 : ℕ) : ℝ))
        atTop (𝓝 (β.cost μ)) := by
  simp_rw [typePartition_eq]
  exact ⟨(h.column_bounds hμ).mono fun _ hn => hn.1, h.column_rate hμ⟩

end EdgeTables
end
end ETCore
