import Papers.EntropyTransport.SwitchUpper

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore ETCore.Forest
namespace Switch

variable {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}

def reward (F : SimpleGraph U) (s : Pattern U) : ℝ :=
  (cc (active F s) : ℝ) * Real.log 2

def score (F : SimpleGraph U) (t : ℝ) (q : Law (Pattern U)) : ℝ :=
  q.entropy + t * q.expect (reward F)

def optimum (φ : F →g G) {X : V → Type} [∀ i, Fintype (X i)] (p : Joint X) : ℝ :=
  ((p.tables G).pull φ).maxEntropy

theorem bundle_optimum (φ : F →g G) {X Y : V → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (p : Joint X) (q : Joint Y) :
    optimum φ (p.bundle q) = optimum φ p + optimum φ q := by
  unfold optimum
  rw [← Law.tables_pull,← Law.tables_pull,← Law.tables_pull,pull_bundle,maximum_bundle]

abbrev Word (j : ℕ) := Fin j → Bool

def B (V : Type) [Fintype V] (j : ℕ) : Reports V (Word j) := model (Word j) V

theorem score_eq (F : SimpleGraph U) (j : ℕ) (q : Law (Pattern U)) :
    score F j q = q.entropy +
      q.expect (fun s => (cc (active F s) : ℝ) * Real.log (Fintype.card (Word j))) := by
  rw [score,← Law.expect_const_mul]
  congr 1
  apply Law.expect_congr
  intro s _
  simp only [reward,Word,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat,Real.log_pow]
  ring

theorem score_le (φ : F →g G) (j : ℕ) {q : Law (Pattern U)} (hq : Fair F q) :
    score F j q ≤ optimum φ (B V j) := by
  rw [score_eq,← fit_entropy]
  exact EdgeTables.entropy_le (fit (Word j) φ hq)

theorem score_attained (φ : F →g G) (j : ℕ) :
    ∃ q : Law (Pattern U), Fair F q ∧ score F j q = optimum φ (B V j) := by
  have hc : ((B V j).tables G).Compatible := ⟨_,rfl⟩
  obtain ⟨p,hp,he,_⟩ := (hc.pull φ).entropy_attained
  have hf := fair_of_extension (Word j) φ hp
  refine ⟨_,hf,le_antisymm (score_le φ _ hf) ?_⟩
  rw [score_eq,optimum,← he]
  exact extension_le (Word j) φ hp
end Switch

#print axioms Switch.bundle_optimum
#print axioms Switch.score_le
#print axioms Switch.score_attained
end
end EntropyTransport
