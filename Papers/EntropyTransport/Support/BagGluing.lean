import Papers.EntropyTransport.Support.Coupling
import Papers.EntropyTransport.Support.Scopes

open scoped Classical
open ETBase

namespace ETCore.Law
noncomputable section

variable {V : Type} [Fintype V] {X : V → Type} [∀ i, Fintype (X i)]
variable {A B : Finset V}

theorem H_union (p : Joint X) (A B : Finset V) :
    p.H (A ∪ B) = (p.push (fun x => (restrictObservation id A x,
        restrictObservation id B x))).entropy :=
  (finiteEntropy_pair_restrictObservation p.val id A B).symm

theorem join_bags (p q : Joint X) (h : p.marginal (A ∩ B) = q.marginal (A ∩ B)) :
    ∃ r : Joint X, r.marginal A = p.marginal A ∧ r.marginal B = q.marginal B ∧
      r.H (A ∪ B) = p.H A + q.H B - p.H (A ∩ B) := by
  let L := ∀ i : A, X i.val
  let R := ∀ i : B, X i.val
  let f := fun (x : L) (i : ↥(A ∩ B)) => x ⟨i, (Finset.mem_inter.mp i.property).1⟩
  let g := fun (x : R) (i : ↥(A ∩ B)) => x ⟨i, (Finset.mem_inter.mp i.property).2⟩
  have hl : (p.marginal A).push f = p.marginal (A ∩ B) :=
    p.push_push (restrictObservation id A) f
  have hr : (q.marginal B).push g = q.marginal (A ∩ B) :=
    q.push_push (restrictObservation id B) g
  have he := hl.trans (h.trans hr.symm)
  let w := glue he
  obtain ⟨d, _⟩ := p.exists_pos
  let merge := fun (z : L × R) (i : V) =>
    if ha : i ∈ A then z.1 ⟨i, ha⟩ else if hb : i ∈ B then z.2 ⟨i, hb⟩ else d i
  have left (z : L × R) : restrictObservation merge A z = z.1 := by
    funext i
    simp only [restrictObservation, merge, dif_pos i.property]
  have right (z : L × R) (hz : w.val z ≠ 0) : restrictObservation merge B z = z.2 := by
    funext i
    by_cases ha : i.val ∈ A
    · simp only [restrictObservation, merge, dif_pos ha]
      exact congrFun (glue_agree he z hz) ⟨i, Finset.mem_inter.mpr ⟨ha, i.property⟩⟩
    · simp only [restrictObservation, merge, dif_neg ha, dif_pos i.property]
  refine ⟨w.push merge, ?_, ?_, ?_⟩
  · exact (w.push_push merge (restrictObservation id A)).trans
      ((w.push_congr (fun z _ => left z)).trans (glue_fst he))
  · exact (w.push_push merge (restrictObservation id B)).trans
      ((w.push_congr right).trans (glue_snd he))
  · rw [H_union, push_push]
    have hw : w.push ((fun x => (restrictObservation id A x, restrictObservation id B x)) ∘
        merge) = w.push id :=
      w.push_congr fun z hz => Prod.ext (left z) (right z hz)
    rw [hw, push_id]
    exact (glue_entropy he).trans (by rw [hl]; rfl)

end
end ETCore.Law
