import Papers.EntropyTransport.Support.Extension
import Papers.EntropyTransport.Support.Gibbs
import Mathlib.Combinatorics.SimpleGraph.Finite

open scoped Classical

namespace ETCore
noncomputable section

variable {I J : Type*} {G : SimpleGraph I} {F : SimpleGraph J} {X : I → Type*}

abbrev Edge (G : SimpleGraph I) := ↥G.edgeSet

namespace Edge

def src (e : Edge G) : I := e.val.out.1

def dst (e : Edge G) : I := e.val.out.2

theorem rep (e : Edge G) : s(e.src, e.dst) = e.val := e.val.out_eq

theorem adj (e : Edge G) : G.Adj e.src e.dst := by
  change s(e.src, e.dst) ∈ G.edgeSet
  rw [e.rep]
  exact e.property

def image (φ : F →g G) (e : Edge F) : Edge G :=
  ⟨e.val.map φ, φ.map_mem_edgeSet e.property⟩

theorem image_rep (φ : F →g G) (e : Edge F) :
    s(φ e.src, φ e.dst) = (image φ e).val := by
  change s(φ e.src, φ e.dst) = e.val.map φ
  exact congrArg (Sym2.map φ) e.rep

end Edge

structure Factors (G : SimpleGraph I) (X : I → Type*) where
  vertex : ∀ i, X i → ℝ
  kernel : ∀ i j, G.Adj i j → X i → X j → ℝ
  transpose : ∀ i j (h : G.Adj i j) a b, kernel i j h a b = kernel j i h.symm b a

namespace Factors

def pull (A : Factors G X) (φ : F →g G) : Factors F (fun u => X (φ u)) where
  vertex u := A.vertex (φ u)
  kernel u v h := A.kernel (φ u) (φ v) (φ.map_adj h)
  transpose _ _ _ _ _ := A.transpose _ _ _ _ _

def Nonnegative (A : Factors G X) : Prop :=
  (∀ i a, 0 ≤ A.vertex i a) ∧ ∀ i j (h : G.Adj i j) a b, 0 ≤ A.kernel i j h a b

def Positive (A : Factors G X) : Prop :=
  (∀ i a, 0 < A.vertex i a) ∧ ∀ i j (h : G.Adj i j) a b, 0 < A.kernel i j h a b

theorem Positive.nonnegative {A : Factors G X} (ha : A.Positive) : A.Nonnegative :=
  ⟨fun i a => (ha.1 i a).le, fun i j h a b => (ha.2 i j h a b).le⟩

theorem Positive.pull {A : Factors G X} (ha : A.Positive) (φ : F →g G) : (A.pull φ).Positive :=
  ⟨fun u => ha.1 (φ u), fun u v h => ha.2 (φ u) (φ v) (φ.map_adj h)⟩

def edge (A : Factors G X) (e : Edge G) (x : ∀ i, X i) : ℝ :=
  A.kernel e.src e.dst e.adj (x e.src) (x e.dst)

theorem edge_eq (A : Factors G X) (x : ∀ i, X i) (e : Edge G) {i j : I}
    (h : G.Adj i j) (he : s(i, j) = e.val) :
    A.edge e x = A.kernel i j h (x i) (x j) := by
  rcases Sym2.eq_iff.mp (he.trans e.rep.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact A.transpose _ _ _ _ _

theorem pull_edge (A : Factors G X) (φ : F →g G) (e : Edge F) (x : ∀ i, X i) :
    (A.pull φ).edge e (fun u => x (φ u)) = A.edge (Edge.image φ e) x :=
  (A.edge_eq x _ (φ.map_adj e.adj) (Edge.image_rep φ e)).symm

variable [Fintype I]

def weight (A : Factors G X) (x : ∀ i, X i) : ℝ :=
  (∏ i, A.vertex i (x i)) * ∏ e : Edge G, A.edge e x

theorem Nonnegative.weight {A : Factors G X} (ha : A.Nonnegative) (x : ∀ i, X i) :
    0 ≤ A.weight x :=
  mul_nonneg (Finset.prod_nonneg fun i _ => ha.1 i (x i))
    (Finset.prod_nonneg fun e _ => ha.2 e.src e.dst e.adj _ _)

theorem Positive.weight {A : Factors G X} (ha : A.Positive) (x : ∀ i, X i) :
    0 < A.weight x :=
  mul_pos (Finset.prod_pos fun i _ => ha.1 i (x i))
    (Finset.prod_pos fun e _ => ha.2 e.src e.dst e.adj _ _)

theorem log_weight (A : Factors G X) (x : ∀ i, X i) (hx : A.weight x ≠ 0) :
    Real.log (A.weight x) =
      (∑ i, Real.log (A.vertex i (x i))) + ∑ e : Edge G, Real.log (A.edge e x) := by
  unfold weight at hx ⊢
  obtain ⟨hv, he⟩ := mul_ne_zero_iff.mp hx
  rw [Real.log_mul hv he, Real.log_prod (Finset.prod_ne_zero_iff.mp hv),
    Real.log_prod (Finset.prod_ne_zero_iff.mp he)]

variable [∀ i, Fintype (X i)]

def partition (A : Factors G X) (μ : ∀ i, Law (X i)) : ℝ :=
  (Law.independent μ).expect A.weight

theorem Positive.partition {A : Factors G X} (ha : A.Positive) (μ : ∀ i, Law (X i)) :
    0 < A.partition μ := (Law.independent μ).expect_pos ha.weight

def vertexEnergy (A : Factors G X) (p : Joint X) (i : I) : ℝ :=
  (p.single i).expect (fun a => Real.log (A.vertex i a))

def edgeEnergy (A : Factors G X) (p : Joint X) (e : Edge G) : ℝ :=
  (p.pair e.src e.dst).expect (fun ab => Real.log (A.kernel e.src e.dst e.adj ab.1 ab.2))

theorem edgeEnergy_eq (A : Factors G X) (p : Joint X) (e : Edge G) :
    A.edgeEnergy p e = p.expect (fun x => Real.log (A.edge e x)) :=
  p.expect_push _ _

theorem energy (A : Factors G X) (p : Joint X) (hp : ∀ x, p.val x ≠ 0 → A.weight x ≠ 0) :
    p.expect (fun x => Real.log (A.weight x)) =
      (∑ i, A.vertexEnergy p i) + ∑ e : Edge G, A.edgeEnergy p e := by
  rw [p.expect_congr (fun x hx => A.log_weight x (hp x hx)), Law.expect_add,
    Law.expect_sum, Law.expect_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => (p.expect_push (fun x => x i)
      (fun a => Real.log (A.vertex i a))).symm
  · exact Finset.sum_congr rfl fun e _ => (A.edgeEnergy_eq p e).symm

theorem energy_eq {A : Factors G X} {p q : Joint X}
    (hp : ∀ x, p.val x ≠ 0 → A.weight x ≠ 0)
    (hq : ∀ x, q.val x ≠ 0 → A.weight x ≠ 0)
    (hv : p.single = q.single) (he : p.tables G = q.tables G) :
    p.expect (fun x => Real.log (A.weight x)) = q.expect (fun x => Real.log (A.weight x)) := by
  rw [A.energy p hp, A.energy q hq]
  congr 1
  · simp only [vertexEnergy, hv]
  · apply Finset.sum_congr rfl
    intro e _
    have h : p.pair e.src e.dst = q.pair e.src e.dst :=
      congrFun (congrFun (congrFun he e.src) e.dst) e.adj
    rw [edgeEnergy, edgeEnergy, h]

end Factors
end
end ETCore
