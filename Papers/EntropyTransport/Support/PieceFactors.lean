import Papers.EntropyTransport.Support.Expansion
import Papers.EntropyTransport.Support.CorrectedProduct

open scoped Classical
open ETBase ETKernel

namespace ETCore
noncomputable section

variable {U V T : Type} {G : SimpleGraph V} {F : SimpleGraph U} {X : V → Type}
variable [Fintype T] [Nonempty T]

namespace Connector

variable {A B : Type}

def value (C : Connector A B) (K : SymmetricKernel T) (a : A → T) (b : B → T) : ℝ :=
  (Law.independent (fun _ : C.Inner => Law.uniform T)).expect
    (fun z => (Network.ofGraph C.graph).weight K (C.read a b z))

theorem value_flip (C : Connector A B) (K : SymmetricKernel T) (a : A → T) (b : B → T) :
    C.flip.value K b a = C.value K a b := by
  unfold value
  refine Law.expect_congr _ fun z _ => ?_
  rw [read_flip]
  rfl

theorem value_nonneg (C : Connector A B) {K : SymmetricKernel T} (h : ∀ a b, 0 ≤ K a b)
    (a : A → T) (b : B → T) : 0 ≤ C.value K a b :=
  Finset.sum_nonneg fun z _ => mul_nonneg ((Law.independent _).nonneg z)
    ((Network.ofGraph C.graph).weight_nonneg h _)

theorem value_le_one (C : Connector A B) {K : SymmetricKernel T} (h : ∀ a b, 0 ≤ K a b)
    (h' : ∀ a b, K a b ≤ 1) (a : A → T) (b : B → T) : C.value K a b ≤ 1 := by
  let p := Law.independent (fun _ : C.Inner => Law.uniform T)
  exact (p.expect_mono (fun z => (Network.ofGraph C.graph).weight_le_one h h'
    (C.read a b z))).trans_eq (p.expect_const 1)

end Connector

namespace Pieces

variable [∀ i, Fintype (X i)] (P : Pieces G X)

def factors (K : SymmetricKernel T) : Factors G (fun i => X i → T) where
  vertex i := (Network.ofGraph (P.piece i)).weight K
  kernel i j e := (P.link i j e).value K
  transpose i j e a b := by rw [P.reverse i j e, Connector.value_flip]

theorem factors_bounds {K : SymmetricKernel T} (h : ∀ a b, 0 ≤ K a b)
    (h' : ∀ a b, K a b ≤ 1) : (P.factors K).Nonnegative ∧ (P.factors K).Bounded :=
  ⟨⟨fun i => (Network.ofGraph (P.piece i)).weight_nonneg h,
    fun i j e => (P.link i j e).value_nonneg h⟩,
    fun i => (Network.ofGraph (P.piece i)).weight_le_one h h',
    fun i j e => (P.link i j e).value_le_one h h'⟩

def siteLaw (X : V → Type) [∀ i, Fintype (X i)] (T : Type) [Fintype T] [Nonempty T]
    (i : V) : Law (X i → T) := Law.independent (fun _ : X i => Law.uniform T)

variable [Fintype V]

omit [Fintype V] in
theorem site_mass (K : SymmetricKernel T) (i : V) :
    (P.factors K).mass (siteLaw X T) i = (Network.ofGraph (P.piece i)).finite K := rfl

def interiorLaw (T : Type) [Fintype T] [Nonempty T] (e : Edge G) : Law (P.Inner e → T) :=
  Law.independent (fun _ : P.Inner e => Law.uniform T)

local instance (priority := high) verticesEq (P : Pieces G X) : DecidableEq P.Vertices :=
  fun a b => Classical.propDecidable (a = b)

local instance (priority := high) edgeEq (G : SimpleGraph V) : DecidableEq (Edge G) :=
  fun a b => Classical.propDecidable (a = b)

omit [Nonempty T] in
theorem integrate_copies (p : Law T) (f : (P.Vertices → T) → ℝ) :
    (Law.independent (fun _ : P.Vertices => p)).expect f =
      (Law.independent (fun i => Law.independent (fun _ : X i => p))).expect
        (fun x => (Law.independent (fun e => Law.independent (fun _ : P.Inner e => p))).expect
          (fun z => f (P.assemble x z))) := by
  unfold Law.expect finiteExpectation
  rw [← (P.assembleEquiv T).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Law.independent_apply, Fintype.prod_sum_type, Fintype.prod_sigma, mul_assoc]
  rfl

theorem finite_expansion (K : SymmetricKernel T) :
    P.expansion.finite K = (P.factors K).partition (siteLaw X T) := by
  change (Law.independent (fun _ : P.Vertices => Law.uniform T)).expect
    (P.expansion.weight K) = _
  rw [integrate_copies, Factors.partition]
  apply Law.expect_congr
  intro x _
  let g (e : Edge G) (z : P.Inner e → T) :=
    (Network.ofGraph (P.connector e).graph).weight K
      ((P.connector e).read (x e.src) (x e.dst) z)
  simp_rw [P.expansion_weight]
  rw [Law.expect_const_mul]
  exact congrArg (fun r => (∏ i, (Network.ofGraph (P.piece i)).weight K (x i)) * r)
    (Law.expect_independent_prod (P.interiorLaw T) g)

omit [Fintype V] in
theorem pull_expansion [Fintype U] (K : SymmetricKernel T) (φ : F →g G) :
    (P.pull φ).expansion.finite K =
      ((P.factors K).pull φ).partition (fun u => siteLaw X T (φ u)) :=
  (P.pull φ).finite_expansion K

end Pieces
end
end ETCore
