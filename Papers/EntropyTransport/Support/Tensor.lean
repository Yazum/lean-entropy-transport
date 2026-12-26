import Papers.EntropyTransport.Support.BlockExpansion
import Papers.EntropyTransport.Support.TypeRealization

open scoped Classical
open ETBase ETKernel

namespace ETCore
noncomputable section

variable {U V J : Type} {G : SimpleGraph V} {X Y : V → Type}

def productAssignments (X Y : V → Type) :
    (∀ i, X i × Y i) ≃ (∀ i, X i) × (∀ i, Y i) where
  toFun z := (fun i => (z i).1, fun i => (z i).2)
  invFun z i := (z.1 i, z.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def Law.tensor {T S : Type} [Fintype T] [Fintype S] (p : Law T) (q : Law S) : Law (T × S) :=
  ⟨fun z => p.val z.1 * q.val z.2, fun _ => mul_nonneg (p.nonneg _) (q.nonneg _), by
    rw [Fintype.sum_prod_type]
    exact (Fintype.sum_mul_sum p.val q.val).symm.trans (by rw [p.mass, q.mass, one_mul])⟩

namespace Factors

def tensor (A : Factors G X) (B : Factors G Y) : Factors G (fun i => X i × Y i) where
  vertex i z := A.vertex i z.1 * B.vertex i z.2
  kernel i j e z w := A.kernel i j e z.1 w.1 * B.kernel i j e z.2 w.2
  transpose i j e z w := by rw [A.transpose i j e, B.transpose i j e]

theorem Test.tensor {A : Factors G X} {B : Factors G Y} (ha : A.Test) (hb : B.Test) :
    (A.tensor B).Test := by
  refine ⟨fun i z => ?_, ⟨fun _ _ => mul_pos (ha.pos.1 _ _) (hb.pos.1 _ _),
    fun i j h _ _ => mul_pos (ha.pos.2 i j h _ _) (hb.pos.2 i j h _ _)⟩,
    ⟨fun i z => ?_, fun i j h z w => ?_⟩⟩
  · simp only [Factors.tensor, ha.plain i, hb.plain i, one_mul]
  · exact mul_le_one₀ (ha.bound.1 _ _) (hb.pos.1 _ _).le (hb.bound.1 _ _)
  · exact mul_le_one₀ (ha.bound.2 i j h _ _) (hb.pos.2 i j h _ _).le (hb.bound.2 i j h _ _)

variable [Fintype J]

def power (A : Factors G X) (J : Type) [Fintype J] : Factors G (fun i => J → X i) where
  vertex i z := ∏ k, A.vertex i (z k)
  kernel i j e z w := ∏ k, A.kernel i j e (z k) (w k)
  transpose i j e z w := Finset.prod_congr rfl fun k _ => A.transpose i j e (z k) (w k)

theorem Test.power {A : Factors G X} (ha : A.Test) (J : Type) [Fintype J] :
    (A.power J).Test :=
  ⟨fun i _ => Finset.prod_eq_one fun _ _ => ha.plain i _,
    ⟨fun i _ => Finset.prod_pos fun _ _ => ha.pos.1 i _,
      fun i j h _ _ => Finset.prod_pos fun _ _ => ha.pos.2 i j h _ _⟩,
    ⟨fun i _ => Finset.prod_le_one (fun _ _ => (ha.pos.1 i _).le) (fun _ _ => ha.bound.1 i _),
      fun i j h _ _ => Finset.prod_le_one (fun _ _ => (ha.pos.2 i j h _ _).le)
        (fun _ _ => ha.bound.2 i j h _ _)⟩⟩

variable [Fintype V]

theorem power_weight (A : Factors G X) (z : ∀ i, J → X i) :
    (A.power J).weight z = ∏ k, A.weight (columns X J z k) := by
  change (∏ i, ∏ k, A.vertex i (z i k)) * (∏ e : Edge G, ∏ k, A.edge e (columns X J z k)) = _
  rw [Finset.prod_comm, Finset.prod_comm (s := (Finset.univ : Finset (Edge G))),
    ← Finset.prod_mul_distrib]
  rfl

variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

theorem tensor_partition (A : Factors G X) (B : Factors G Y)
    (μ : ∀ i, Law (X i)) (ν : ∀ i, Law (Y i)) :
    (A.tensor B).partition (fun i => (μ i).tensor (ν i)) = A.partition μ * B.partition ν := by
  unfold partition Law.expect finiteExpectation
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type (fun z : (∀ i, X i) × (∀ i, Y i) =>
    (Law.independent μ).val z.1 * A.weight z.1 * ((Law.independent ν).val z.2 * B.weight z.2))]
  refine Fintype.sum_equiv (productAssignments X Y) _ _ fun z => ?_
  let x := fun i => (z i).1
  let y := fun i => (z i).2
  change (∏ i, (μ i).val (x i) * (ν i).val (y i)) *
    ((∏ i, A.vertex i (x i) * B.vertex i (y i)) * ∏ e : Edge G, A.edge e x * B.edge e y) =
    (Law.independent μ).val x * A.weight x * ((Law.independent ν).val y * B.weight y)
  simp only [Law.independent_apply, weight, Finset.prod_mul_distrib]
  ring

theorem power_partition (A : Factors G X) (μ : ∀ i, Law (X i)) (J : Type) [Fintype J] :
    (A.power J).partition (fun i => (μ i).iid J) = A.partition μ ^ Fintype.card J := by
  have h := Law.iid_columns (J := J) μ (fun w => ∏ k, A.weight (w k))
  simp only [partition]
  have hw : (A.power J).weight = fun z => ∏ k, A.weight (columns X J z k) :=
    funext (A.power_weight (J := J))
  rw [hw]
  rw [h, Law.iid, Law.expect_independent_prod (fun _ : J => Law.independent μ)
    (fun _ => A.weight), Finset.prod_const, Finset.card_univ]

theorem block_power (A : Factors G X) (ha : A.Test) (p : Law V) (μ : ∀ i, Law (X i))
    (F : SimpleGraph U) [Fintype U] (J : Type) [Fintype J] :
    finiteDensity F (p.blocks (fun i => (μ i).iid J)).asFinite (A.power J).block =
      ∑ φ : F →g G, (∏ u, p.val (φ u)) * (A.pull φ).partition (fun u => μ (φ u)) ^
        Fintype.card J := by
  rw [block_expansion _ (ha.power J).plain]
  exact Finset.sum_congr rfl fun φ _ =>
    congrArg _ ((A.pull φ).power_partition (fun u => μ (φ u)) J)

end Factors
end
end ETCore
