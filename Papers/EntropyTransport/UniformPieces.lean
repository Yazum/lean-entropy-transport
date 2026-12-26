import Papers.EntropyTransport.Placed

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore ETBase
namespace Assembly
variable {U V A : Type} [Fintype U] [Fintype V] [Fintype A] {F : SimpleGraph U} {G : SimpleGraph V}

theorem of_iso (e : F ≃g G) (W : Graphon) : W.homDensity F = W.homDensity G := by
  have h (D : SimpleGraph U) (E : SimpleGraph V) (a : D ≃g E) : Compares D E 1 := by
    apply compares_of_finite zero_le_one
    intro T _ _ K
    rw [Real.rpow_one,homDensity_source_iso D E K a]
  have h' : Compares G F 1 := by
    apply compares_of_finite zero_le_one
    intro T _ _ K
    rw [Real.rpow_one,homDensity_source_iso F G K e]
  apply le_antisymm
  · simpa only [Real.rpow_one] using h' W
  · simpa only [Real.rpow_one] using h F G e W

variable (P : Pieces G (fun _ => A))

def source_iso (h : Uniform P) (φ ψ : F →g G) :
    (P.pull φ).expansion.graph ≃g (P.pull ψ).expansion.graph :=
  (source_rename P h φ ψ).iso

theorem compare (h : Uniform P) {w : Law (F →g G)} {c : ℝ}
    (hw : Certificate w c) (hc : 0 < c)
    (hF : ∀ i, ∃ j, F.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j)
    (φ : F →g G) (hg : Function.Injective P.expansion.ends)
    (hf : Function.Injective (P.pull φ).expansion.ends) :
    Compares (P.pull φ).expansion.graph P.expansion.graph c := by
  intro W
  have ha (ψ : w.Atoms) := (source_rename P h ψ.val φ).simple hf
  have hh := (P.replace_simple hw hc hF hG hg ha W).1
  have he (ψ : w.Atoms) := of_iso (source_iso P h ψ.val φ) W
  simp_rw [he] at hh
  rw [← Real.rpow_sum_of_nonneg (W.homDensity_nonneg _) (fun ψ _ => ψ.property.le),
    show (∑ ψ : w.Atoms, w.val ψ.val) = 1 from w.restrict.mass, Real.rpow_one] at hh
  exact hh
end Assembly

#print axioms Assembly.source_iso
#print axioms Assembly.compare
end
end EntropyTransport
