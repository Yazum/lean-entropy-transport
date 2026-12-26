import Papers.EntropyTransport.Pinning

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore Filter ETBase
open scoped Topology
namespace Pins
variable {V : Type} [Fintype V] {H : SimpleGraph V} {w : Law (H →g H)}

def inside (H : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj a b := H.Adj a b ∧ a ∈ S ∧ b ∈ S
  symm := fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- A pinned count with required and allowed image sets. -/
def sumOn (H : SimpleGraph V) (R S : Finset V) (i j : V) (P : V × V → ℝ) : ℝ :=
  ∑ x : V → V, if (∀ a b, H.Adj a b → H.Adj (x a) (x b)) ∧
    (∀ a, x a ∈ S) ∧ (∀ b ∈ R, ∃ a, x a = b) then P (x i,x j) else 0

theorem sumOn_empty (hH : ∀ i, ∃ j, H.Adj i j) (S : Finset V)
    (i j : V) (P : V × V → ℝ) :
    sumOn H ∅ S i j P = pin (Factors.adjacency H (inside H S)) i j P := by
  unfold sumOn pin
  refine sum_congr rfl fun x _ => ?_
  rw [Factors.adjacency_weight]
  have h : (∀ a b, H.Adj a b → (inside H S).Adj (x a) (x b)) ↔
      (∀ a b, H.Adj a b → H.Adj (x a) (x b)) ∧
      (∀ a, x a ∈ S) ∧ (∀ b ∈ (∅ : Finset V), ∃ a, x a = b) := by
    constructor
    · intro hx
      refine ⟨fun a b hab => (hx a b hab).1,?_,by simp⟩
      intro a
      obtain ⟨b,hab⟩ := hH a
      exact (hx a b hab).2.1
    · exact fun hx a b hab => ⟨hx.1 a b hab,hx.2.1 a,hx.2.1 b⟩
  simp only [h,ite_mul,one_mul,zero_mul]

theorem sumOn_insert (H : SimpleGraph V) (R S : Finset V) (v i j : V)
    (P : V × V → ℝ) : sumOn H (insert v R) S i j P =
      sumOn H R S i j P - sumOn H R (S.erase v) i j P := by
  unfold sumOn
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have he : (∀ a, x a ∈ S.erase v) ↔ (∀ a, x a ∈ S) ∧ ¬ ∃ a, x a = v := by
    simp only [mem_erase,forall_and,not_exists,ne_eq]
    exact and_comm
  simp only [Finset.forall_mem_insert,he]
  by_cases hx : ∃ a, x a = v <;> simp [hx]

theorem sumOn_eq (hw : Certificate w 1) (hH : ∀ i, ∃ j, H.Adj i j)
    (φ : w.Atoms) {i j : V} (hij : H.Adj i j) (P : V × V → ℝ)
    (R S : Finset V) : sumOn H R S i j P = sumOn H R S (φ.val i) (φ.val j) P := by
  induction R using Finset.induction_on generalizing S with
  | empty => rw [sumOn_empty hH,sumOn_empty hH,pin_adj hw hH φ hij]
  | @insert v R _ ih => rw [sumOn_insert,sumOn_insert,ih S,ih (S.erase v)]

theorem endo_iso {x : V → V} (hx : ∀ a b, H.Adj a b → H.Adj (x a) (x b))
    (hs : Function.Surjective x) : ∃ f : H ≃g H, ∀ a, f a = x a := by
  have hi := Finite.injective_iff_surjective.mpr hs
  let E := {z : V × V // H.Adj z.1 z.2}
  let q : E → E := fun z => ⟨(x z.val.1,x z.val.2),hx _ _ z.property⟩
  have hq : Function.Injective q := by
    intro y z hyz
    exact Subtype.ext (Prod.ext (hi (congrArg (fun a : E => a.val.1) hyz))
      (hi (congrArg (fun a : E => a.val.2) hyz)))
  have hrev (a b : V) (h : H.Adj (x a) (x b)) : H.Adj a b := by
    obtain ⟨z,hz⟩ := Finite.surjective_of_injective hq ⟨(x a,x b),h⟩
    have h1 : z.val.1 = a := hi (congrArg (fun y : E => y.val.1) hz)
    have h2 : z.val.2 = b := hi (congrArg (fun y : E => y.val.2) hz)
    rw [← h1,← h2]
    exact z.property
  exact ⟨{ toEquiv := Equiv.ofBijective x ⟨hi,hs⟩
           map_rel_iff' := fun {a b} => ⟨hrev a b,hx a b⟩ },fun _ => rfl⟩

end Pins

#print axioms Pins.sumOn_eq
#print axioms Pins.endo_iso
end
end EntropyTransport
