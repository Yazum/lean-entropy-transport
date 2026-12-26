import Papers.EntropyTransport.SwitchPair
import Papers.EntropyTransport.ActiveGraph

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore ETCore.Forest
namespace Switch
variable {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}
variable (A : Type) [Fintype A] [Nonempty A]

def Fair (F : SimpleGraph U) (q : Law (Pattern U)) : Prop :=
  ∀ i j, F.Adj i j → (q.push fun s => (s i,s j)) = Law.uniform (Bool × Bool)

theorem uniform_fair (F : SimpleGraph U) : Fair F (Law.uniform (Pattern U)) :=
  fun _ _ h => two_uniform Bool h.ne

def flags (x : U → Bool × A) : Pattern U := fun i => (x i).1

attribute [local instance 2000] dec

theorem model_flags (V : Type) [Fintype V] :
    (model A V).push (flags A) = Law.uniform (Pattern V) := by
  apply law_ext
  intro f
  rw [Law.expect_push, model, broadcast_expect]
  apply Law.expect_congr
  intro s _
  exact Law.expect_const _ (f s)

theorem fair_of_extension (φ : F →g G) {p : Reports U A}
    (hp : p ∈ ((model A V).tables G |>.pull φ).extensions) :
    Fair F (p.push (flags A)) := by
  intro i j h
  let f := fun z : (Bool × A) × (Bool × A) => (z.1.1, z.2.1)
  have he := EdgeTables.mem_extensions.mp hp i j h
  change p.pair i j = (model A V).pair (φ i) (φ j) at he
  have he' := congrArg (fun z => Law.push z f) he
  simp only [Law.pair, Law.push_push] at he'
  rw [Law.push_push]
  refine he'.trans ?_
  have hu := two_uniform Bool (φ.map_adj h).ne
  rw [← model_flags A V, Law.push_push] at hu
  exact hu

theorem fit (φ : F →g G) {q : Law (Pattern U)} (h : Fair F q) :
    broadcast A q (part F) ∈ ((model A V).tables G |>.pull φ).extensions := by
  rw [EdgeTables.mem_extensions]
  intro i j e
  change _ = (model A V).pair (φ i) (φ j)
  apply law_ext
  intro f
  rw [pair_expect A q _ (part_eq e), h i j e, model,
    pair_expect A _ _ (channel_eq (φ.map_adj e).ne), two_uniform Bool (φ.map_adj e).ne]

theorem fit_entropy (F : SimpleGraph U) (q : Law (Pattern U)) :
    (broadcast A q (part F)).entropy = q.entropy +
      q.expect (fun s => (cc (active F s) : ℝ) * Real.log (Fintype.card A)) := by
  rw [broadcast_entropy A q _ (part_surjective F)]
  simp only [cc,Nat.card_eq_fintype_card]
end Switch

#print axioms Switch.fair_of_extension
#print axioms Switch.fit
#print axioms Switch.fit_entropy
end
end EntropyTransport
