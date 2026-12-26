import Papers.EntropyTransport.Support.BlockExpansion

open scoped Classical Topology
open Filter ETBase

namespace ETCore
noncomputable section

namespace Law

variable {T : Type} [Fintype T]

abbrev Atoms (p : Law T) := {a : T // 0 < p.val a}

def restrict (p : Law T) : Law p.Atoms :=
  ⟨fun a => p.val a.val, fun _ => p.nonneg _, by
    refine Eq.trans (Fintype.sum_of_injective Subtype.val Subtype.val_injective
      _ p.val ?_ (fun _ => rfl)) p.mass
    intro x hx
    exact le_antisymm (not_lt.mp fun h => hx ⟨⟨x,h⟩, rfl⟩) (p.nonneg x)⟩

theorem restrict_positive (p : Law T) : p.restrict.Positive := fun a => a.property

end Law

namespace Factors

variable {U V : Type} {G : SimpleGraph V} {F : SimpleGraph U} {X : V → Type}
variable [∀ i, Fintype (X i)] (A : Factors G X) (μ : ∀ i, Law (X i))

def restrict : Factors G (fun i => (μ i).Atoms) where
  vertex i a := A.vertex i a.val
  kernel i j e a b := A.kernel i j e a.val b.val
  transpose _ _ _ _ _ := A.transpose _ _ _ _ _

theorem Test.restrict {A : Factors G X} (ha : A.Test) (μ : ∀ i, Law (X i)) :
    (A.restrict μ).Test :=
  ⟨fun i a => ha.plain i a.val, ⟨fun i a => ha.pos.1 i a.val,
      fun i j e a b => ha.pos.2 i j e a.val b.val⟩,
    ⟨fun i a => ha.bound.1 i a.val, fun i j e a b => ha.bound.2 i j e a.val b.val⟩⟩

omit [∀ i, Fintype (X i)] in
theorem Nonnegative.pull {A : Factors G X} (ha : A.Nonnegative) (φ : F →g G) :
    (A.pull φ).Nonnegative :=
  ⟨fun i => ha.1 (φ i), fun i j e => ha.2 (φ i) (φ j) (φ.map_adj e)⟩

variable [Fintype V]

theorem restrict_partition :
    (A.restrict μ).partition (fun i => (μ i).restrict) = A.partition μ := by
  let ι (x : ∀ i, (μ i).Atoms) : ∀ i, X i := fun i => (x i).val
  have hi : Function.Injective ι :=
    fun _ _ h => funext fun i => Subtype.ext (congrFun h i)
  refine Fintype.sum_of_injective ι hi _ _ ?_ (fun _ => rfl)
  intro x hx
  have hn : ¬∀ i, 0 < (μ i).val (x i) := fun h => hx ⟨fun i => ⟨x i, h i⟩, rfl⟩
  push Not at hn
  obtain ⟨i, h⟩ := hn
  apply mul_eq_zero_of_left
  exact Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm h ((μ i).nonneg _))

variable {A μ}

theorem Nonnegative.partition_pos_iff (ha : A.Nonnegative) :
    0 < A.partition μ ↔ ∃ x, (∀ i, (μ i).val (x i) ≠ 0) ∧ A.weight x ≠ 0 := by
  have hn : ∀ x ∈ Finset.univ, 0 ≤ (Law.independent μ).val x * A.weight x :=
    fun x _ => mul_nonneg ((Law.independent μ).nonneg x) (ha.weight x)
  rw [partition, Law.expect, finiteExpectation, Finset.sum_pos_iff_of_nonneg hn]
  constructor
  · rintro ⟨x, _, hx⟩
    obtain ⟨hx, hw⟩ := mul_ne_zero_iff.mp hx.ne'
    exact ⟨x, fun i => Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i), hw⟩
  · rintro ⟨x, hx, hw⟩
    refine ⟨x, Finset.mem_univ _, lt_of_le_of_ne (hn x (Finset.mem_univ _)) (Ne.symm ?_)⟩
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hx i) hw

theorem Nonnegative.partition_pos_pull [Fintype U] (ha : A.Nonnegative)
    (hp : 0 < A.partition μ) (φ : F →g G) :
    0 < (A.pull φ).partition (fun i => μ (φ i)) := by
  obtain ⟨x, hx, hw⟩ := ha.partition_pos_iff.mp hp
  refine (ha.pull φ).partition_pos_iff.mpr ⟨fun i => x (φ i), fun i => hx (φ i), ?_⟩
  obtain ⟨hv, he⟩ := mul_ne_zero_iff.mp hw
  apply mul_ne_zero
  · exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mp hv (φ i) (Finset.mem_univ _)
  · apply Finset.prod_ne_zero_iff.mpr
    intro e _
    rw [pull_edge]
    exact Finset.prod_ne_zero_iff.mp he _ (Finset.mem_univ _)

end Factors
end
end ETCore
