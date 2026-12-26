import Papers.EntropyTransport.CycleExcess

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore
namespace Switch
variable {V : Type}

def parity (C S : Finset V) : ℝ := (-1 : ℝ) ^ (C.card - S.card)

theorem cancel (C : Finset V) {i : V} (hi : i ∈ C) (f : Finset V → ℝ)
    (hf : ∀ S, f (insert i S) = f S) :
    ∑ S ∈ C.powerset, parity C S * f S = 0 := by
  rw [← insert_erase hi]
  rw [sum_powerset_insert (notMem_erase i C),← sum_add_distrib]
  apply sum_eq_zero
  intro S hS
  have h := mem_powerset.mp hS
  have hn := notMem_mono h (notMem_erase i C)
  have hl := card_le_card h
  have hd : (insert i (C.erase i)).card - S.card =
      (insert i (C.erase i)).card - (insert i S).card + 1 := by
    rw [card_insert_of_notMem hn,card_insert_of_notMem (notMem_erase i C)]
    omega
  rw [hf,parity,parity,hd,pow_succ]
  ring

variable [Fintype V]

def direction (C : Finset V) (s : V → Bool) :=
  ∑ S ∈ C.powerset, if marked S = s then parity C S else 0

theorem test_direction (C : Finset V) (f : (V → Bool) → ℝ) :
    ∑ s, direction C s * f s = ∑ S ∈ C.powerset, parity C S * f (marked S) := by
  unfold direction
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem mass_zero {C : Finset V} (h : 3 ≤ C.card) : ∑ s, direction C s = 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < C.card by omega)
  have he := test_direction C (fun _ => 1)
  rw [cancel C hi (fun _ => 1) (fun _ => rfl)] at he
  simpa only [mul_one] using he

theorem pair_zero {C : Finset V} (h : 3 ≤ C.card) (i j : V) (f : Bool × Bool → ℝ) :
    ∑ s, direction C s * f (s i,s j) = 0 := by
  have hn : ¬ C ⊆ {i,j} := by
    intro hs
    have hle := (card_le_card hs).trans (card_insert_le i {j})
    rw [card_singleton] at hle
    omega
  obtain ⟨a,ha,hij⟩ := not_subset.mp hn
  simp only [mem_insert,mem_singleton,not_or] at hij
  rw [test_direction C (fun s => f (s i,s j))]
  apply cancel C ha
  intro S
  simp [marked,Ne.symm hij.1,Ne.symm hij.2]

end Switch

#print axioms Switch.mass_zero
#print axioms Switch.pair_zero
end
end EntropyTransport
