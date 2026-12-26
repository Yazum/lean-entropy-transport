import Papers.EntropyTransport.SwitchProduct
import Papers.EntropyTransport.Support.UniformMaps
import Papers.EntropyTransport.Support.ForestLabels

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore ETBase
namespace Switch
variable {I J A B : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]

theorem law_ext {p q : Law A} (h : ∀ f : A → ℝ, p.expect f = q.expect f) : p = q := by
  apply Subtype.ext
  funext a
  simpa [Law.expect,finiteExpectation] using h (fun x => if a = x then 1 else 0)

/-- Sampling an alphabet that depends on the first draw. -/
def mix (p : Law I) {X : I → Type} [∀ i, Fintype (X i)] (k : ∀ i, Law (X i)) :
    Law (Σ i, X i) :=
  ⟨fun z => p.val z.1 * (k z.1).val z.2, fun _ => mul_nonneg (p.nonneg _) (Law.nonneg _ _), by
    rw [Fintype.sum_sigma, ← p.mass]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∑ y, p.val i * (k i).val y) = p.val i
    rw [← Finset.mul_sum, (k i).mass, mul_one]⟩

variable {X : I → Type} [∀ i, Fintype (X i)]

theorem mix_expect (p : Law I) (k : ∀ i, Law (X i)) (g : (Σ i, X i) → ℝ) :
    (mix p k).expect g = p.expect (fun i => (k i).expect fun x => g ⟨i,x⟩) := by
  simp only [Law.expect,finiteExpectation,mix,Fintype.sum_sigma,Finset.mul_sum,mul_assoc]

theorem mix_entropy (p : Law I) (k : ∀ i, Law (X i)) :
    (mix p k).entropy = p.entropy + p.expect (fun i => (k i).entropy) := by
  simp only [Law.entropy,finiteEntropy,mix,Fintype.sum_sigma,Real.negMulLog_mul,
    Law.expect,finiteExpectation,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, (k i).mass, one_mul]

/-- Restricting a uniform array to any distinct list of coordinates. -/
theorem restrict_uniform (A : Type) [Fintype A] [Nonempty A] {f : I → J}
    (hf : Function.Injective f) :
    (Law.uniform (J → A)).push (fun y => y ∘ f) = Law.uniform (I → A) := by
  let p : (J → A) → Set.range f → A := fun y i => y i.val
  let e := (Equiv.ofInjective f hf).symm.arrowCongr (Equiv.refl A)
  have he : (Law.uniform (J → A)).push p = Law.uniform (Set.range f → A) := by
    apply Subtype.ext
    convert! finitePushforward_uniform_restrict (β := fun _ => A) (· ∈ Set.range f) using 1
    funext x
    simp only [Law.uniform, uniformFiniteWeight]
    congr!
  have h := Law.uniform_equiv e
  rw [← he, Law.push_push] at h
  exact h

theorem one_uniform (A : Type) [Fintype A] [Nonempty A] (i : I) :
    (Law.uniform (I → A)).push (fun x => x i) = Law.uniform A := by
  rw [Law.uniform_independent (fun _ : I => A)]
  exact Law.independent_single _ _

theorem two_uniform (A : Type) [Fintype A] [Nonempty A] {i j : I} (hij : i ≠ j) :
    (Law.uniform (I → A)).push (fun x => (x i,x j)) = Law.uniform (A × A) := by
  let f := fun b : Bool => if b then i else j
  have hf : Function.Injective f := by
    intro a b
    cases a <;> cases b <;> simp [f,hij,hij.symm]
  let e : (Bool → A) ≃ A × A := ⟨fun y => (y true,y false),
    fun z b => if b then z.1 else z.2, fun y => by funext b; cases b <;> rfl, fun _ => rfl⟩
  have he := Law.uniform_equiv e
  have hr : (Law.uniform (I → A)).push (fun x => x ∘ f) = Law.uniform (Bool → A) := by
    convert! restrict_uniform A hf using 1
    all_goals congr!
  rw [← hr, Law.push_push] at he
  exact he
end Switch

#print axioms Switch.mix_entropy
#print axioms Switch.two_uniform
end
end EntropyTransport
