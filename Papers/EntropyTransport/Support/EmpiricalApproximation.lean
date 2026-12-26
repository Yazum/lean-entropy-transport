import Papers.EntropyTransport.Support.TypeClassAsymptotics
import Mathlib.Algebra.Order.Floor.Semiring

open scoped BigOperators Classical Topology
open Filter

namespace ETBase

noncomputable section

variable {Ω Ξ : Type*} [Fintype Ω]

theorem continuous_finitePushforward_weights (f : Ω → Ξ) :
    Continuous (fun p : Ω → ℝ => finitePushforward p f) := by
  apply continuous_pi
  intro y
  unfold finitePushforward
  apply continuous_finsetSum
  intro x _
  split_ifs <;> fun_prop

end

end ETBase
