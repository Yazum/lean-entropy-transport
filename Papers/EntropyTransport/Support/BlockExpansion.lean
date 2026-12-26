import Papers.EntropyTransport.Support.KernelBridge

open scoped Classical
open ETBase ETKernel

namespace ETCore
noncomputable section

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V} {X : V → Type}

namespace Factors

def Plain (A : Factors G X) : Prop := ∀ i a, A.vertex i a = 1

def Bounded (A : Factors G X) : Prop :=
  (∀ i a, A.vertex i a ≤ 1) ∧ ∀ i j (h : G.Adj i j) a b, A.kernel i j h a b ≤ 1

structure Test (A : Factors G X) : Prop where
  plain : A.Plain
  pos : A.Positive
  bound : A.Bounded

theorem Test.pull {A : Factors G X} (h : A.Test) (φ : F →g G) : (A.pull φ).Test :=
  ⟨fun i => h.plain (φ i), h.pos.pull φ, fun i => h.bound.1 (φ i),
    fun _ _ e => h.bound.2 _ _ (φ.map_adj e)⟩

def block (A : Factors G X) : SymmetricKernel (Σ i, X i) where
  val x y := if h : G.Adj x.1 y.1 then A.kernel _ _ h x.2 y.2 else 0
  symm x y := by
    by_cases h : G.Adj x.1 y.1
    · rw [dif_pos h, dif_pos h.symm, A.transpose]
    · rw [dif_neg h, dif_neg (mt SimpleGraph.Adj.symm h)]

theorem Test.block_nonneg {A : Factors G X} (h : A.Test) (x y : Σ i, X i) :
    0 ≤ A.block x y := by
  simp only [block]
  split
  · exact (h.pos.2 _ _ _ _ _).le
  · exact le_rfl

theorem Test.block_le_one {A : Factors G X} (h : A.Test) (x y : Σ i, X i) :
    A.block x y ≤ 1 := by
  simp only [block]
  split
  · exact h.bound.2 _ _ _ _ _
  · exact zero_le_one

end Factors

def labelsEquiv (U : Type) (X : V → Type) :
    (U → Σ i, X i) ≃ (Σ ψ : U → V, ∀ u, X (ψ u)) where
  toFun f := ⟨fun u => (f u).1, fun u => (f u).2⟩
  invFun z u := ⟨z.1 u, z.2 u⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype U] [Fintype V] [∀ i, Fintype (X i)]

def Law.blocks (p : Law V) (μ : ∀ i, Law (X i)) : Law (Σ i, X i) :=
  ⟨fun x => p.val x.1 * (μ x.1).val x.2, fun x => mul_nonneg (p.nonneg _) ((μ _).nonneg _), by
    rw [Fintype.sum_sigma]
    refine Eq.trans (Finset.sum_congr rfl ?_) p.mass
    intro i _
    change ∑ a, p.val i * (μ i).val a = p.val i
    rw [← Finset.mul_sum, (μ i).mass, mul_one]⟩

theorem sum_hom (F : SimpleGraph U) (G : SimpleGraph V) (f : (U → V) → ℝ)
    (hz : ∀ ψ i j, F.Adj i j → ¬G.Adj (ψ i) (ψ j) → f ψ = 0) :
    ∑ ψ, f ψ = ∑ φ : F →g G, f φ := by
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun ψ : U → V => ∀ i j, F.Adj i j → G.Adj (ψ i) (ψ j)) f]
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun ψ :
    {ψ : U → V // ¬ ∀ i j, F.Adj i j → G.Adj (ψ i) (ψ j)} => f ψ.val) (by
      intro ψ _
      have h := ψ.property
      push Not at h
      obtain ⟨i, j, e, hn⟩ := h
      exact hz _ _ _ e hn), add_zero]
  exact ((homEquivAssignments F G).sum_comp (fun ψ => f ψ.val)).symm

namespace Factors

omit [Fintype V] [∀ i, Fintype (X i)] in
theorem block_product (A : Factors G X) (ha : A.Plain) (φ : F →g G)
    (x : ∀ u, X (φ u)) :
    (∏ e ∈ F.edgeFinset, A.block.edgeValue (fun u => ⟨φ u, x u⟩) e) =
      (A.pull φ).weight x := by
  rw [weight, show (∏ i, (A.pull φ).vertex i (x i)) = 1 from
    Finset.prod_eq_one fun i _ => ha _ _, one_mul,
    Finset.prod_subtype (p := fun e => e ∈ F.edgeSet) F.edgeFinset
      (fun _ => SimpleGraph.mem_edgeFinset) _]
  apply Finset.prod_congr rfl
  intro e _
  rw [← Edge.rep e, SymmetricKernel.edgeValue_mk]
  exact dif_pos (φ.map_adj (Edge.adj e))

theorem block_expansion (A : Factors G X) (ha : A.Plain) (p : Law V)
    (μ : ∀ i, Law (X i)) (F : SimpleGraph U) :
    finiteDensity F (p.blocks μ).asFinite A.block =
      ∑ φ : F →g G, (∏ u, p.val (φ u)) * (A.pull φ).partition (fun u => μ (φ u)) := by
  let g (z : Σ ψ : U → V, ∀ u, X (ψ u)) :=
    (p.blocks μ).asFinite.assignmentMass ((labelsEquiv U X).symm z) *
      ∏ e ∈ F.edgeFinset, A.block.edgeValue ((labelsEquiv U X).symm z) e
  have hz (ψ : U → V) (i j : U) (he : F.Adj i j) (hn : ¬G.Adj (ψ i) (ψ j)) :
      ∑ x, g ⟨ψ, x⟩ = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (SimpleGraph.mem_edgeFinset.mpr
      (show s(i, j) ∈ F.edgeSet from he))
    rw [SymmetricKernel.edgeValue_mk]
    exact dif_neg hn
  change (∑ x, g (labelsEquiv U X x)) = _
  rw [Equiv.sum_comp, Fintype.sum_sigma, sum_hom F G _ hz]
  apply Finset.sum_congr rfl
  intro φ _
  rw [partition, Law.expect, finiteExpectation, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change (∏ u, p.val (φ u) * (μ (φ u)).val (x u)) *
    (∏ e ∈ F.edgeFinset, A.block.edgeValue (fun u => ⟨φ u, x u⟩) e) = _
  rw [A.block_product ha φ x, Finset.prod_mul_distrib, mul_assoc]
  rfl

end Factors
end
end ETCore
