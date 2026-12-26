import Papers.EntropyTransport.SwitchOptimum

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore
namespace Switch
variable {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}
    {A B : Type} [Fintype A] [Fintype B]

abbrev ArrayLaw (V A : Type) [Fintype V] [Fintype A] := Joint fun _ : V => A

def recode (e : A ≃ B) (p : ArrayLaw V A) : ArrayLaw V B :=
  p.relabel (fun _ => e)

theorem undo (e : A ≃ B) (p : ArrayLaw V A) : recode e.symm (recode e p) = p := by
  unfold recode Law.relabel
  rw [Law.push_push]
  refine Eq.trans ?_ p.push_id
  congr 1
  funext x i
  exact e.symm_apply_apply (x i)

theorem recode_pull (e : A ≃ B) (p : ArrayLaw V A) (f : U → V) :
    (recode e p).pull f = recode e (p.pull f) := by
  unfold recode Law.relabel Law.pull
  rw [Law.push_push, Law.push_push]
  rfl

theorem recode_le (φ : F →g G) (e : A ≃ B) (p : ArrayLaw V A) :
    optimum φ p ≤ optimum φ (recode e p) := by
  have hc : (p.tables G).Compatible := ⟨p,rfl⟩
  obtain ⟨r,hr,he,_⟩ := (hc.pull φ).entropy_attained
  rw [optimum,← he,← Law.relabel_entropy r (Y := fun _ => B) (fun _ => e)]
  refine EdgeTables.entropy_le (β := ((recode e p).tables G).pull φ) ?_
  rw [EdgeTables.mem_extensions]
  intro i j h
  change _ = (recode e p).pair (φ i) (φ j)
  rw [recode, pair_map, pair_map,EdgeTables.mem_extensions.mp hr i j h]
  rfl

theorem recode_optimum (φ : F →g G) (e : A ≃ B) (p : ArrayLaw V A) :
    optimum φ (recode e p) = optimum φ p :=
  le_antisymm ((recode_le φ e.symm (recode e p)).trans_eq (congrArg (optimum φ) (undo e p)))
    (recode_le φ e p)

theorem recode_single [Nonempty A] [Nonempty B] (e : A ≃ B) {p : ArrayLaw V A} {i : V}
    (h : p.single i = Law.uniform A) : (recode e p).single i = Law.uniform B := by
  rw [recode,Law.relabel_single,h,Law.uniform_equiv]
end Switch

#print axioms Switch.recode_optimum
#print axioms Switch.recode_pull
#print axioms Switch.recode_single
end
end EntropyTransport
