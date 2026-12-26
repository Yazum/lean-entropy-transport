import Papers.EntropyTransport.Support.TypeClassTables
import Mathlib.Analysis.SpecialFunctions.Stirling

open scoped BigOperators Classical Topology
open Filter

namespace ETBase

noncomputable section

variable {J Ω Ξ : Type*} [Fintype J] [Fintype Ω]

theorem sum_wordCount (w : J → Ω) : ∑ a, wordCount w a = Fintype.card J := by
  simpa only [wordCount, Fintype.card_sigma] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv w)

omit [Fintype Ω] in
theorem wordCount_le (w : J → Ω) (a : Ω) : wordCount w a ≤ Fintype.card J :=
  Fintype.card_subtype_le _

def empiricalWeight (w : J → Ω) (a : Ω) : ℝ := wordCount w a / (Fintype.card J : ℝ)

omit [Fintype Ω] in
theorem empiricalWeight_nonneg (w : J → Ω) (a : Ω) : 0 ≤ empiricalWeight w a := by
  unfold empiricalWeight
  positivity

@[simp] theorem sum_empiricalWeight [Nonempty J] (w : J → Ω) : ∑ a, empiricalWeight w a = 1 := by
  have hN : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [empiricalWeight, ← Finset.sum_div, ← Nat.cast_sum, sum_wordCount, div_self hN]

omit [Fintype Ω] in
theorem finitePushforward_uniformWordWeight (w : J → Ω) :
    finitePushforward (fun _ : J => (Fintype.card J : ℝ)⁻¹) w = empiricalWeight w := by
  funext a
  simp only [finitePushforward, empiricalWeight, wordCount, Fintype.card_subtype]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

theorem empiricalWeight_pushforward [Fintype Ξ] (w : J → Ω) (f : Ω → Ξ) :
    finitePushforward (empiricalWeight w) f = empiricalWeight (f ∘ w) := by
  rw [← finitePushforward_uniformWordWeight w, finitePushforward_comp]
  exact finitePushforward_uniformWordWeight (f ∘ w)

end

end ETBase
