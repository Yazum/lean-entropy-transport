import Papers.EntropyTransport.Sixteen
import Papers.EntropyTransport.CycleGap

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore ETBase
namespace Switch

variable {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}

theorem separates (hn : ¬ F.IsAcyclic) (φ : F →g G) :
    optimum φ (minus V) < optimum φ (plus V) := by
  rw [minus,plus,joint,joint,recode_optimum,recode_optimum,bundle_optimum,bundle_optimum]
  exact gap hn φ

theorem separates_average (hn : ¬ F.IsAcyclic) (w : Law (F →g G)) :
    w.expect (fun φ => optimum φ (minus V)) < w.expect (fun φ => optimum φ (plus V)) := by
  obtain ⟨φ,hφ⟩ := w.exists_pos
  exact Finset.sum_lt_sum (fun ψ _ => mul_le_mul_of_nonneg_left (separates hn ψ).le (w.nonneg ψ))
    ⟨φ,mem_univ _,mul_lt_mul_of_pos_left (separates hn φ) hφ⟩

theorem separates_maximum (hn : ¬ F.IsAcyclic) (h : Nonempty (F →g G)) :
    univ.sup' univ_nonempty (fun φ : F →g G => optimum φ (minus V)) <
      univ.sup' univ_nonempty (fun φ : F →g G => optimum φ (plus V)) := by
  rw [Finset.sup'_lt_iff]
  intro φ hφ
  exact (separates hn φ).trans_le (Finset.le_sup' (fun ψ => optimum ψ (plus V)) hφ)
end Switch

#print axioms Switch.separates
#print axioms Switch.separates_average
#print axioms Switch.separates_maximum
end
end EntropyTransport
