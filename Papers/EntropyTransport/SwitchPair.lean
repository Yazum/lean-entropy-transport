import Papers.EntropyTransport.Broadcast
import Papers.EntropyTransport.Support.Composition

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore
namespace Switch
variable {V : Type} [Fintype V]
variable (A : Type) [Fintype A] [Nonempty A]
variable {K : Pattern V → Type} [∀ s, Fintype (K s)]

def readPair (f : (Bool × A) × (Bool × A) → ℝ) (z : Bool × Bool) : ℝ :=
  if z.1 = true ∧ z.2 = true then
    (Law.uniform A).expect fun a => f ((z.1,a),(z.2,a))
  else (Law.uniform (A × A)).expect fun a => f ((z.1,a.1),(z.2,a.2))

theorem pair_expect (q : Law (Pattern V)) (g : ∀ s, V → K s) {i j : V}
    (h : ∀ s, g s i = g s j ↔ s i = true ∧ s j = true)
    (f : (Bool × A) × (Bool × A) → ℝ) :
    ((broadcast A q g).pair i j).expect f =
      (q.push fun s => (s i,s j)).expect (readPair A f) := by
  rw [Law.pair, Law.expect_push, broadcast_expect, Law.expect_push]
  apply Law.expect_congr
  intro s _
  simp only [Function.comp_apply, readPair]
  split
  next ht =>
    have he := (h s).mpr ht
    rw [← one_uniform A (g s j), Law.expect_push, he]
    rfl
  next ht =>
    have he := mt (h s).mp ht
    rw [← two_uniform A he, Law.expect_push]
    rfl

omit [Fintype V] in
theorem channel_eq {i j : V} (hne : i ≠ j) (s : Pattern V) :
    channel s i = channel s j ↔ s i = true ∧ s j = true := by
  unfold channel
  cases s i <;> cases s j <;> simp [hne]

attribute [local instance 2000] dec

theorem model_single (i : V) : (model A V).single i = Law.uniform (Bool × A) := by
  apply law_ext
  intro f
  rw [Law.single, Law.expect_push, model, broadcast_expect, ← Law.tensor_uniform,
    ETCore.Law.expect_tensor, ← one_uniform Bool i, Law.expect_push]
  apply Law.expect_congr
  intro s _
  simp only [Function.comp_apply]
  rw [← one_uniform A (channel s i), Law.expect_push]
  rfl
end Switch

#print axioms Switch.pair_expect
#print axioms Switch.model_single
end
end EntropyTransport
