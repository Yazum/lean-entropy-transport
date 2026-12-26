import Papers.EntropyTransport.Support.InformationTransport
import Papers.EntropyTransport.Support.Loads
import Papers.EntropyTransport.Support.GibbsExtension

open scoped Classical

namespace ETCore
noncomputable section

variable {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}
variable {X : V → Type} [∀ i, Fintype (X i)] {μ : ∀ i, Law (X i)} {A : Factors G X}
variable {c : ℝ} {w : Law (F →g G)}

namespace Factors

def gibbsLaw (A : Factors G X) (ha : A.Positive) (μ : ∀ i, Law (X i)) : Joint X :=
  (Law.independent μ).gibbs A.weight ha.nonnegative.weight (ha.partition μ)

theorem gibbsLaw_positive (ha : A.Positive) (hμ : ∀ i, (μ i).Positive) :
    (A.gibbsLaw ha μ).Positive :=
  Law.gibbs_positive (Law.independent_positive hμ) ha.weight

def logEnergy (A : Factors G X) (p : Joint X) : ℝ :=
  p.expect fun x => Real.log (A.weight x)

theorem log_partition_eq (ha : A.Positive) (hG : ∀ i, ∃ j, G.Adj i j)
    (hμ : ∀ i, (μ i).Positive) :
    Real.log (A.partition μ) =
      A.logEnergy (A.gibbsLaw ha μ) - ((A.gibbsLaw ha μ).tables G).cost μ := by
  unfold gibbsLaw
  rw [← A.gibbs_cost ha.nonnegative hG hμ (ha.partition μ)]
  exact Law.gibbs_value _ _ _ _

theorem trial_gap (ha : A.Positive) (hG : ∀ i, ∃ j, G.Adj i j) (hμ : ∀ i, (μ i).Positive)
    {p q : Joint X} (hq : q ∈ (p.tables G).extensions)
    (hmin : q.kl (Law.independent μ) = (p.tables G).cost μ) :
    Real.log (A.partition μ) =
      A.logEnergy p - (p.tables G).cost μ + q.kl (A.gibbsLaw ha μ) := by
  have hE : A.logEnergy q = A.logEnergy p :=
    energy_eq (fun x _ => (ha.weight x).ne') (fun x _ => (ha.weight x).ne')
      (funext (EdgeTables.single_eq hq (show p ∈ (p.tables G).extensions from rfl) hG)) hq
  rw [← hE, ← hmin]
  exact Law.gibbs_identity (Law.independent_positive hμ) ha.weight q

theorem trial_bound (ha : A.Positive) (hG : ∀ i, ∃ j, G.Adj i j) (hμ : ∀ i, (μ i).Positive)
    (p : Joint X) :
    A.logEnergy p - (p.tables G).cost μ ≤ Real.log (A.partition μ) := by
  have hb : (p.tables G).Compatible := ⟨p, rfl⟩
  obtain ⟨q, hq, he, _⟩ := hb.cost_attained hμ
  rw [trial_gap ha hG hμ hq he]
  exact le_add_of_nonneg_right (Law.kl_nonneg ((gibbsLaw_positive ha hμ).supports q))

theorem Test.logEnergy {A : Factors G X} (ha : A.Test) (p : Joint X) :
    A.logEnergy p = ∑ e, A.edgeEnergy p e := by
  rw [Factors.logEnergy, A.energy p (fun x _ => (ha.pos.weight x).ne')]
  have hz (i : V) : A.vertexEnergy p i = 0 := by
    unfold vertexEnergy
    simp_rw [ha.plain i, Real.log_one, Law.expect_const]
  simp only [hz, Finset.sum_const_zero, zero_add]

theorem Test.edgeEnergy_nonpos {A : Factors G X} (ha : A.Test) (p : Joint X) (e : Edge G) :
    A.edgeEnergy p e ≤ 0 := by
  rw [edgeEnergy_eq]
  exact (p.expect_mono (g := fun _ => 0) (fun x => Real.log_nonpos
    (ha.pos.nonnegative.2 e.src e.dst e.adj (x e.src) (x e.dst))
    (ha.bound.2 e.src e.dst e.adj _ _))).trans_eq (p.expect_const _)

theorem pull_edgeEnergy (A : Factors G X) (p : Joint X) (φ : F →g G) (e : Edge F) :
    (A.pull φ).edgeEnergy (p.pull φ) e = A.edgeEnergy p (Edge.image φ e) := by
  rw [edgeEnergy_eq, edgeEnergy_eq, Law.pull, Law.expect_push]
  exact p.expect_congr fun x _ => congrArg Real.log (A.pull_edge φ e x)

theorem Test.energy_load {A : Factors G X} (ha : A.Test) (w : Law (F →g G)) (p : Joint X) :
    w.expect (fun φ => (A.pull φ).logEnergy (p.pull φ)) =
      ∑ b, edgeLoad w b * A.edgeEnergy p b := by
  rw [edgeLoad, Law.load_sum]
  refine w.expect_congr fun φ _ => ?_
  rw [(ha.pull φ).logEnergy]
  exact Finset.sum_congr rfl fun e _ => A.pull_edgeEnergy p φ e

end Factors

theorem InformationTransport.partition (h : InformationTransport w c)
    (hF : ∀ i, ∃ j, F.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j)
    (hl : ∀ b, edgeLoad w b ≤ c) : PartitionTransport w c := by
  apply partitionTransport_of_positive
  intro X _ μ hμ A ha
  let p := A.gibbsLaw ha.pos μ
  have hc := h X μ hμ (p.tables G) ⟨p, rfl⟩
  have he : c * A.logEnergy p ≤ w.expect (fun φ => (A.pull φ).logEnergy (p.pull φ)) := by
    rw [ha.energy_load, ha.logEnergy, Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonpos_right (hl b) (ha.edgeEnergy_nonpos p b)
  rw [Factors.log_partition_eq ha.pos hG hμ, mul_sub]
  refine (sub_le_sub he hc).trans ?_
  rw [← Law.expect_sub]
  apply w.expect_mono
  intro φ
  have hi := Factors.trial_bound (ha.pos.pull φ) hF (μ := fun u => μ (φ u))
    (fun u => hμ (φ u)) (p.pull φ)
  rwa [Law.tables_pull] at hi

end
end ETCore
