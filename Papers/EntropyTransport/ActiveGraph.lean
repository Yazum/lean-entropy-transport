import Papers.EntropyTransport.Support.ForestLabels

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore ETCore.Forest SimpleGraph
namespace Switch
variable {V : Type} [Fintype V] {F : SimpleGraph V}

def active (F : SimpleGraph V) (s : V → Bool) : Finset (ETCore.Edge F) :=
  univ.filter fun e => s e.src = true ∧ s e.dst = true

theorem active_adj {i j : V} {s : V → Bool} :
    (selected (active F s)).Adj i j ↔ F.Adj i j ∧ s i = true ∧ s j = true := by
  constructor
  · rintro ⟨e,h,r⟩
    refine ⟨ETCore.Edge.of_rep r, ?_⟩
    have ht := (mem_filter.mp h).2
    rcases ETCore.Edge.flip_cases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ht
    · exact ht.symm
  · rintro ⟨h,hi,hj⟩
    let e : ETCore.Edge F := ⟨s(i,j), h⟩
    have he : s(i,j) = e.val := rfl
    refine ⟨e, mem_filter.mpr ⟨mem_univ _, ?_⟩, he⟩
    rcases ETCore.Edge.flip_cases he with ⟨hi',hj'⟩|⟨hi',hj'⟩
    · exact ⟨hi' ▸ hi,hj' ▸ hj⟩
    · exact ⟨hj' ▸ hj,hi' ▸ hi⟩

def part (F : SimpleGraph V) (s : V → Bool) : V → (selected (active F s)).ConnectedComponent :=
  (selected (active F s)).connectedComponentMk

theorem part_surjective (F : SimpleGraph V) (s : V → Bool) : Function.Surjective (part F s) :=
  Quot.ind fun v => ⟨v, rfl⟩

theorem part_eq {i j : V} (h : F.Adj i j) (s : V → Bool) :
    part F s i = part F s j ↔ s i = true ∧ s j = true := by
  have fst {u v : V} (hne : u ≠ v) (he : part F s u = part F s v) : s u = true := by
    obtain ⟨w⟩ := ConnectedComponent.exact he
    cases w with
    | nil => exact (hne rfl).elim
    | cons a _ => exact (active_adj.mp a).2.1
  exact ⟨fun he => ⟨fst h.ne he, fst h.ne.symm he.symm⟩,
    fun a => ConnectedComponent.connectedComponentMk_eq_of_adj (active_adj.mpr ⟨h,a⟩)⟩

end Switch

#print axioms Switch.active_adj
#print axioms Switch.part_eq
end
end EntropyTransport
