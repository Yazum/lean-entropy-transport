import Papers.EntropyTransport.Surjective

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore Filter ETBase
open scoped Topology
namespace Pins
variable {V : Type} [Fintype V] {H : SimpleGraph V} {w : Law (H →g H)}

theorem ordered_orbit (hw : Certificate w 1) (hH : ∀ i, ∃ j, H.Adj i j)
    (φ : w.Atoms) {i j : V} (hij : H.Adj i j) :
    ∃ f : H ≃g H, f i = φ.val i ∧ f j = φ.val j := by
  let P : V × V → ℝ := fun z => if z = (φ.val i,φ.val j) then 1 else 0
  have hP (z : V × V) : 0 ≤ P z := by unfold P; split <;> simp
  have hpos : 0 < sumOn H univ univ i j P := by
    rw [sumOn_eq hw hH φ hij]
    unfold sumOn
    refine sum_pos' (fun _ _ => by split; exact hP _; exact le_rfl) ?_
    refine ⟨id,mem_univ _,?_⟩
    rw [if_pos ⟨fun _ _ h => h,fun _ => mem_univ _,fun b _ => ⟨b,rfl⟩⟩]
    simp [P]
  unfold sumOn at hpos
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  split at hx
  · rename_i h
    obtain ⟨f,hf⟩ := endo_iso h.1 (fun b => h.2.2 b (mem_univ _))
    have he : (x i,x j) = (φ.val i,φ.val j) := by
      by_contra hn
      exact hx (if_neg hn)
    exact ⟨f,(hf i).trans (congrArg Prod.fst he),(hf j).trans (congrArg Prod.snd he)⟩
  · exact (hx rfl).elim

theorem support_orbits (hw : Certificate w 1) (hH : ∀ i, ∃ j, H.Adj i j)
    (φ : H →g H) (hφ : 0 < w.val φ) :
    (∀ i, (vertexRel H).r i (φ i)) ∧
    ∀ e : Edge H, (edgeRel H).r e (Edge.image φ e) := by
  constructor
  · intro i
    obtain ⟨j,hij⟩ := hH i
    obtain ⟨f,hf,_⟩ := ordered_orbit hw hH ⟨φ,hφ⟩ hij
    exact ⟨f,hf⟩
  intro e
  obtain ⟨f,h1,h2⟩ := ordered_orbit hw hH ⟨φ,hφ⟩ e.adj
  change f e.src = φ e.src at h1
  change f e.dst = φ e.dst at h2
  refine ⟨f,Subtype.ext ?_⟩
  change e.val.map f = e.val.map φ
  rw [← e.rep]
  change s(f e.src, f e.dst) = s(φ e.src, φ e.dst)
  rw [h1,h2]

end Pins

#print axioms Pins.ordered_orbit
#print axioms Pins.support_orbits
end
end EntropyTransport
