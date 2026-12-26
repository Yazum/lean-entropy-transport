import Papers.EntropyTransport.FiniteSum
import Papers.EntropyTransport.EdgeMask

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore ETKernel ETBase
namespace Collapse

variable {V : Type} [Fintype V] {G : SimpleGraph V} {X : V → Type}
    {A : Factors G X} [∀ i, Fintype (X i)] {μ : ∀ i, Law (X i)}

omit [Fintype V] [∀ i, Fintype (X i)] in
theorem power_plain (ha : A.Plain) (J : Type) [Fintype J] : (A.power J).Plain :=
  fun i x => Finset.prod_eq_one (s := univ) (f := fun k => A.vertex i (x k)) fun k _ => ha i (x k)

omit [Fintype V] [∀ i, Fintype (X i)] in
theorem power_pos (ha : A.Positive) (J : Type) [Fintype J] : (A.power J).Positive :=
  ⟨fun i x => Finset.prod_pos (s := univ) (f := fun k => A.vertex i (x k)) fun k _ => ha.1 i (x k),
    fun i j h x y => Finset.prod_pos (s := univ) (f := fun k => A.kernel i j h (x k) (y k))
      fun k _ => ha.2 i j h (x k) (y k)⟩

theorem power_Z (A : Factors G X) (μ : ∀ i, Law (X i)) (J : Type) [Fintype J] (φ : G →g G) :
    Z (A.power J) (fun i => (μ i).iid J) φ = Z A μ φ ^ Fintype.card J := by
  have he := (A.pull φ).power_partition (fun u => μ (φ u)) J
  exact he

def mass (G : SimpleGraph V) (p : Law V) := ∑ φ : G →g G, ∏ i, p.val (φ i)

theorem mask_bound (hp : A.Plain) (hpos : A.Positive)
    (hc : ∀ φ, Good φ → Z A μ φ ≤ 1) (p : Law V) (J : Type) [Fintype J] (b : Edge G) :
    finiteDensity G (p.blocks (fun i => (μ i).iid J)).asFinite
      (mask (A.power J) b).block ≤ mass G p := by
  have hm : (mask (A.power J) b).Plain := power_plain hp J
  rw [Factors.block_expansion _ hm]
  apply Finset.sum_le_sum
  intro φ _
  apply mul_le_of_le_one_right (prod_nonneg fun i _ => p.nonneg (φ i))
  change Z (mask (A.power J) b) (fun i => (μ i).iid J) φ ≤ 1
  rw [mask_partition,power_Z]
  split
  next h =>
    exact pow_le_one₀ (show 0 ≤ Z A μ φ from by
      exact le_of_lt (hpos.pull φ |>.partition _)) (hc φ fun a d => (h a).trans (h d).symm)
  next => exact zero_le_one

theorem amplify (hw : WeaklyNorming G) (e : Edge G)
    (hp : A.Plain) (ha : A.Positive) (hc : ∀ φ, Good φ → Z A μ φ ≤ 1)
    (p : Law V) (J : Type) [Fintype J] :
    (∏ i, p.val i) * A.partition μ ^ Fintype.card J ≤
      ((Fintype.card (Edge G) : ℝ) *
        (mass G p) ^ (1 / (Fintype.card (Edge G) : ℝ))) ^ Fintype.card (Edge G) := by
  let M := A.power J
  let ν := fun i => (μ i).iid J
  have h := sum_bound hw e (p.blocks ν) (fun b => (mask M b).block)
    (fun b => mask_nonneg (power_pos ha J).nonnegative b) M.block (mask_sum M)
    (mass G p) (mask_bound hp ha hc p J)
  refine le_trans ?_ h
  rw [Factors.block_expansion _ (power_plain hp J)]
  change _ ≤ ∑ φ : G →g G, (∏ i, p.val (φ i)) * Z (A.power J) (fun i => (μ i).iid J) φ
  simp only [power_Z]
  exact Factors.block_lower ha p μ (Fintype.card J)

/-- Positive edge factors need not be at most one. The bound one is
imposed only on the monochromatic collapse partition functions. -/
theorem capacity (hw : WeaklyNorming G) (e : Edge G)
    (hp : A.Plain) (ha : A.Positive) (hc : ∀ φ, Good φ → Z A μ φ ≤ 1) :
    A.partition μ ≤ 1 := by
  haveI : Nonempty V := ⟨e.src⟩
  let p := Law.uniform V
  let B := ((Fintype.card (Edge G) : ℝ) *
    (mass G p) ^ (1 / (Fintype.card (Edge G) : ℝ))) ^ Fintype.card (Edge G)
  have hpos : 0 < ∏ i, p.val i := prod_pos fun i _ => uniformFiniteWeight_pos i
  apply ETCore.recover_rate (b := B) (ha.partition μ) zero_le_one hpos
  intro n
  rw [one_pow,mul_one]
  simpa only [Fintype.card_fin] using amplify hw e hp ha hc p (Fin n)
end Collapse

#print axioms Collapse.mask_bound
#print axioms Collapse.capacity
end
end EntropyTransport
