import Papers.EntropyTransport.Support.EntropyDefinitions
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.GroupTheory.GroupAction.Quotient

open scoped BigOperators Classical

namespace ETBase

noncomputable section

variable {J Ω Ξ : Type*} [Fintype J]

local instance : Fintype (DomMulAct (Equiv.Perm J)) :=
  Fintype.ofEquiv (Equiv.Perm J) DomMulAct.mk

abbrev WordTypeClass (w : J → Ω) :=
  ↥(MulAction.orbit (DomMulAct (Equiv.Perm J)) w)

instance wordTypeClassFintype (w : J → Ω) : Fintype (WordTypeClass w) :=
  (Finite.finite_mulAction_orbit (M := DomMulAct (Equiv.Perm J)) w).fintype

instance wordTypeClassNonempty (w : J → Ω) : Nonempty (WordTypeClass w) :=
  ⟨⟨w, MulAction.mem_orbit_self w⟩⟩

omit [Fintype J] in
theorem mem_wordTypeClass_iff (w v : J → Ω) :
    v ∈ MulAction.orbit (DomMulAct (Equiv.Perm J)) w ↔
      ∃ σ : Equiv.Perm J, w ∘ σ = v := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨DomMulAct.mk.symm σ, hσ⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨DomMulAct.mk σ, hσ⟩

def wordCount (w : J → Ω) (a : Ω) : ℕ := Fintype.card {j // w j = a}

theorem wordCount_precompose (w : J → Ω) (σ : Equiv.Perm J) (a : Ω) :
    wordCount (w ∘ σ) a = wordCount w a := by
  apply Fintype.card_congr
  exact Equiv.subtypeEquiv σ (fun _ => Iff.rfl)

theorem mem_wordTypeClass_iff_counts (w v : J → Ω) :
    v ∈ MulAction.orbit (DomMulAct (Equiv.Perm J)) w ↔
      ∀ a, wordCount v a = wordCount w a := by
  rw [mem_wordTypeClass_iff]
  constructor
  · rintro ⟨σ, rfl⟩ a
    exact wordCount_precompose w σ a
  · intro h
    let e (a : Ω) : {j // v j = a} ≃ {j // w j = a} := Fintype.equivOfCardEq (h a)
    exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩

def typeClassMap (w : J → Ω) (f : Ω → Ξ) : WordTypeClass w → WordTypeClass (f ∘ w) :=
  fun x => ⟨f ∘ x.1, by
    obtain ⟨σ, hσ⟩ := (mem_wordTypeClass_iff w x.1).mp x.2
    apply (mem_wordTypeClass_iff _ _).mpr
    exact ⟨σ, by rw [← hσ]; rfl⟩⟩

theorem typeClass_card_mul_factorials [Fintype Ω] (w : J → Ω) :
    Fintype.card (WordTypeClass w) * (∏ a, (wordCount w a).factorial) = (Fintype.card J).factorial := by
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
    (DomMulAct (Equiv.Perm J)) w
  have hstab : Fintype.card (MulAction.stabilizer (DomMulAct (Equiv.Perm J)) w) =
      ∏ a, (wordCount w a).factorial := by
    calc
      _ = Fintype.card {σ : Equiv.Perm J // w ∘ σ = w} := by
        apply Fintype.card_congr
        exact Equiv.subtypeEquiv DomMulAct.mk.symm (fun _ => DomMulAct.mem_stabilizer_iff)
      _ = _ := DomMulAct.stabilizer_card w
  have hgroup : Fintype.card (DomMulAct (Equiv.Perm J)) = (Fintype.card J).factorial := by
    rw [Fintype.card_congr DomMulAct.mk.symm, Fintype.card_perm]
  simpa only [hstab, hgroup] using h

end

end ETBase
