import Papers.EntropyTransport.FiniteNorm

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore ETKernel
namespace Collapse
variable {V T I : Type} [Fintype V] [Fintype T] {G : SimpleGraph V}

def sumKernel (s : Finset I) (K : I → SymmetricKernel T) : SymmetricKernel T :=
  ⟨fun x y => ∑ i ∈ s, K i x y,fun x y => sum_congr rfl fun i _ => (K i).symm x y⟩

omit [Fintype T] in
theorem kernel_ext {K L : SymmetricKernel T} (h : ∀ x y, K x y = L x y) : K = L := by
  obtain ⟨k,hk⟩ := K
  obtain ⟨l,hl⟩ := L
  have he : k = l := funext fun x => funext fun y => h x y
  subst l
  rfl

theorem finite_sum (hw : WeaklyNorming G) (e : Edge G) (p : Law T) (K : I → SymmetricKernel T)
    (hk : ∀ i x y, 0 ≤ K i x y) (s : Finset I) :
    finiteRoot G p (sumKernel s K) ≤ ∑ i ∈ s, finiteRoot G p (K i) := by
  haveI : Nonempty (Edge G) := ⟨e⟩
  induction s using Finset.induction_on with
  | empty =>
    have hz : sumKernel ∅ K = SymmetricKernel.const 0 := kernel_ext fun x y => by simp [sumKernel]
    have hn : G.edgeSet.ncard = Fintype.card (Edge G) := Nat.card_eq_fintype_card
    rw [hz,finiteRoot,finiteDensity_const,hn,zero_pow Fintype.card_ne_zero,
      Real.zero_rpow (by positivity),sum_empty]
  | @insert i s h ih =>
    have he : sumKernel (insert i s) K = plus (K i) (sumKernel s K) :=
      kernel_ext fun x y => Finset.sum_insert h
    rw [he,Finset.sum_insert h]
    exact (finite_triangle hw p _ _ (hk i)
      (fun x y => sum_nonneg (fun j _ => hk j x y))).trans (add_le_add le_rfl ih)

theorem sum_bound (hw : WeaklyNorming G) (e : Edge G) (p : Law T)
    (K : Edge G → SymmetricKernel T) (hk : ∀ i x y, 0 ≤ K i x y)
    (A : SymmetricKernel T) (he : ∀ x y, A x y = ∑ b, K b x y)
    (B : ℝ) (hc : ∀ b, finiteDensity G p.asFinite (K b) ≤ B) :
    finiteDensity G p.asFinite A ≤
      ((Fintype.card (Edge G) : ℝ) * B ^ (1 / (Fintype.card (Edge G) : ℝ))) ^
        Fintype.card (Edge G) := by
  have ha (x y : T) : 0 ≤ A x y := by rw [he]; exact sum_nonneg fun b _ => hk b x y
  rw [← finite_pow e p A ha]
  apply pow_le_pow_left₀ (Real.rpow_nonneg (finiteDensity_nonneg G _ _ ha) _)
  have hh : A = sumKernel univ K := kernel_ext he
  rw [hh]
  refine (finite_sum hw e p K hk univ).trans ?_
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  exact sum_le_sum (fun b _ => Real.rpow_le_rpow
    (finiteDensity_nonneg G _ _ (hk b)) (hc b) (by positivity))

end Collapse

#print axioms Collapse.finite_sum
#print axioms Collapse.sum_bound
end
end EntropyTransport
