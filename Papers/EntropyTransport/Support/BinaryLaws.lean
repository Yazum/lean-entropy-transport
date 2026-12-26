import Papers.EntropyTransport.Support.ScopeProducts
import Mathlib.Data.ZMod.Basic

open scoped Classical
open ETBase

namespace ETCore.Scopes
noncomputable section

variable {V : Type} [Fintype V] {s : Finset (Finset V)}
  {I J : V → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]

theorem H_single {X : V → Type} [∀ i, Fintype (X i)] (p : Joint X) (i : V) :
    p.H {i} = (p.single i).entropy := by
  apply finiteEntropy_pushforward_eq_of_same_fibers p.val (restrictObservation id {i})
    (fun x => x i)
  intro x y
  constructor
  · exact fun h => congrFun h ⟨i, Finset.mem_singleton_self _⟩
  · intro h
    funext j
    obtain ⟨j, hj⟩ := j
    obtain rfl := Finset.mem_singleton.mp hj
    exact h

end
end ETCore.Scopes
