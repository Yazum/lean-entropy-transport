import Papers.EntropyTransport.Support.ConditionalEntropyInequalities

open scoped BigOperators Classical

namespace ETBase

noncomputable section

variable {Ω Ξ Z T I J : Type*} [Fintype Ω] [Fintype Ξ] [Fintype Z] [Fintype T]

theorem finiteEntropy_pushforward_eq_of_same_fibers (w : Ω → ℝ)
    (X : Ω → Ξ) (Y : Ω → Z)
    (h : ∀ x y, X x = X y ↔ Y x = Y y) :
    finiteEntropy (finitePushforward w X) = finiteEntropy (finitePushforward w Y) := by
  have hm (x : Ω) : finitePushforward w X (X x) = finitePushforward w Y (Y x) := by
    simp only [finitePushforward, h]
  simp only [finiteEntropy_pushforward_eq, finiteExpectation, hm]

theorem conditionalEntropy_eq_of_same_fibers {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (X : Ω → Ξ) (X' : Ω → Z) (Y : Ω → T)
    (h : ∀ x y, X x = X y ↔ X' x = X' y) :
    conditionalEntropy w X Y = conditionalEntropy w X' Y := by
  rw [conditionalEntropy_eq_sub hw X Y, conditionalEntropy_eq_sub hw X' Y]
  congr 1
  apply finiteEntropy_pushforward_eq_of_same_fibers
  intro x y
  simp only [Prod.mk.injEq, h]

variable {α : I → Type*} [∀ i, Fintype (α i)]

omit [Fintype Ω] [∀ i, Fintype (α i)] in
theorem restrictObservation_pair_same_fibers (X : Ω → ∀ i, α i)
    (A B : Finset I) (x y : Ω) :
    (restrictObservation X A x, restrictObservation X B x) =
      (restrictObservation X A y, restrictObservation X B y) ↔
      restrictObservation X (A ∪ B) x = restrictObservation X (A ∪ B) y := by
  constructor
  · intro h
    have hA := congrArg Prod.fst h
    have hB := congrArg Prod.snd h
    funext i
    rcases Finset.mem_union.mp i.property with hi | hi
    · exact congrFun hA ⟨i.val, hi⟩
    · exact congrFun hB ⟨i.val, hi⟩
  · intro h
    apply Prod.ext
    · funext i
      exact congrFun h ⟨i.val, Finset.mem_union_left B i.property⟩
    · funext i
      exact congrFun h ⟨i.val, Finset.mem_union_right A i.property⟩

theorem finiteEntropy_pair_restrictObservation (w : Ω → ℝ)
    (X : Ω → ∀ i, α i) (A B : Finset I) :
    finiteEntropy (finitePushforward w
      (fun x => (restrictObservation X A x, restrictObservation X B x))) =
      entropyVector w X (A ∪ B) :=
  finiteEntropy_pushforward_eq_of_same_fibers w _ _
    (restrictObservation_pair_same_fibers X A B)

theorem conditionalEntropy_restrictObservation {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (X : Ω → ∀ i, α i) (A B : Finset I) :
    conditionalEntropy w (restrictObservation X A) (restrictObservation X B) =
      entropyVector w X (A ∪ B) - entropyVector w X B := by
  rw [conditionalEntropy_eq_sub hw, finiteEntropy_pair_restrictObservation]
  rfl

theorem entropyVector_conditional_subadditivity {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (X : Ω → ∀ i, α i) (A B C : Finset I) :
    0 ≤ entropyVector w X (A ∪ C) + entropyVector w X (B ∪ C) -
      entropyVector w X C - entropyVector w X (A ∪ B ∪ C) := by
  have h := conditionalEntropy_pair_le_sum hw
    (restrictObservation X A) (restrictObservation X B) (restrictObservation X C)
  rw [conditionalEntropy_eq_of_same_fibers hw _ (restrictObservation X (A ∪ B))
    (restrictObservation X C) (restrictObservation_pair_same_fibers X A B)] at h
  simp only [conditionalEntropy_restrictObservation hw] at h
  linarith

variable {β : J → Type*} [∀ j, Fintype (β j)]

end
end ETBase
