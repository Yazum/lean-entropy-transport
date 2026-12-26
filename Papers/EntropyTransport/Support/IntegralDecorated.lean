import Papers.EntropyTransport.Support.TypedSampling
import Papers.EntropyTransport.Support.IntegralFactors

open scoped Classical Topology
open MeasureTheory Filter

namespace ETCore
noncomputable section

variable {U V J : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}
variable {X : V → Type} {w : Law (F →g G)} {c : ℝ}

def Factors.precompose {Y : V → Type} (A : Factors G X) (s : ∀ i, Y i → X i) :
    Factors G Y where
  vertex i a := A.vertex i (s i a)
  kernel i j e a b := A.kernel i j e (s i a) (s j b)
  transpose _ _ _ _ _ := A.transpose _ _ _ _ _

namespace Decoration

def sample (D : Decoration w X) (x : J → ∀ i, X i) : Decoration w (fun _ => J) :=
  fun φ => (D φ).precompose (fun u k => x k (φ.val u))

variable {D : Decoration w X}

theorem sample_nonneg (h : ∀ φ, (D φ).Nonnegative) (x : J → ∀ i, X i) :
    ∀ φ, (D.sample x φ).Nonnegative :=
  fun φ => ⟨fun u k => (h φ).1 u (x k (φ.val u)), fun u v e a b =>
    (h φ).2 u v e (x a (φ.val u)) (x b (φ.val v))⟩

theorem sample_inequality [Fintype J] [Nonempty J] (hw : Certificate w c) (hc : 0 < c)
    (hF : ∀ i, ∃ j, F.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j)
    (h : ∀ φ, (D φ).Nonnegative) (x : J → ∀ i, X i) :
    Sampling.average (D.combined c ∘ Sampling.select (X := X) id) x ^ c ≤
      ∏ φ : w.Atoms, Sampling.average
        ((D φ).weight ∘ Sampling.select (X := X) φ.val) x ^ w.val φ.val := by
  simp_rw [← Sampling.uniform_average]
  exact finite_independent hw hc hF hG (sample_nonneg h x) (fun _ => Law.uniform J)

variable [∀ i, MeasurableSpace (X i)] {ν : ∀ i, Measure (X i)}
  [∀ i, IsProbabilityMeasure (ν i)]

theorem independent_integral (hw : Certificate w c) (hc : 0 < c)
    (hF : ∀ i, ∃ j, F.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j)
    (h : ∀ φ, (D φ).Admissible (fun u => ν (φ.val u))) :
    (∫ x, D.combined c x ∂Measure.pi ν) ^ c ≤
      ∏ φ : w.Atoms, (D φ).integral (fun u => ν (φ.val u)) ^ w.val φ.val := by
  obtain ⟨x, ht, hs⟩ := Sampling.typed ν (fun φ : w.Atoms => ⇑φ.val)
    (D.combined c) (fun φ => (D φ).weight)
    (combined_integrable hc.le h) (combined_bound hc.le h)
    (fun φ => (h φ).integrable) (fun φ => (h φ).weight_bound)
  exact le_of_tendsto_of_tendsto' (ht.rpow_const (Or.inr hc.le))
    (tendsto_finsetProd Finset.univ (fun φ _ => (hs φ).rpow_const (Or.inr φ.property.le)))
    (fun n => sample_inequality hw hc hF hG (fun φ => (h φ).nonneg) (x n))

theorem decorated (hw : Certificate w c) (hc : 0 < c)
    (hF : ∀ i, ∃ j, F.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j)
    (h : ∀ φ, (D φ).Admissible (fun u => ν (φ.val u))) (x₀ : ∀ i, X i) :
    (D.target c x₀).integral ν ^ c ≤
      ∏ φ : w.Atoms, (D φ).integral (fun u => ν (φ.val u)) ^ w.val φ.val := by
  rw [Factors.integral, show (D.target c x₀).weight = D.combined c from
    funext (D.target_weight c x₀ (fun φ => (h φ).nonneg))]
  exact independent_integral hw hc hF hG h

end Decoration
end
end ETCore
