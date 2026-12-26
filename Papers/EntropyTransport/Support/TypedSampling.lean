import Papers.EntropyTransport.Support.SamplingLimit

open scoped Classical Topology
open Filter MeasureTheory ETBase

namespace ETCore.Sampling
noncomputable section

variable {K U V J Ω : Type} [Fintype K] [Fintype U] [Fintype V] [Fintype J]

theorem uniform_average [Nonempty J] (f : (U → Ω) → ℝ) (x : J → Ω) :
    (Law.independent (fun _ : U => Law.uniform J)).expect (fun a => f (x ∘ a)) =
      average f x := by
  simp only [Law.expect, finiteExpectation, Law.independent_apply, Law.uniform,
    uniformFiniteWeight, Finset.prod_const, Finset.card_univ, ← Finset.mul_sum, average]
  rw [div_pow, one_pow, one_div, div_eq_mul_inv, mul_comm]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem one_and_family (f : (V → Ω) → ℝ) (g : K → (U → Ω) → ℝ)
    (hf : Integrable f (samples μ V)) (bf : ∃ B, ∀ y, |f y| ≤ B)
    (hg : ∀ k, Integrable (g k) (samples μ U)) (bg : ∀ k, ∃ B, ∀ y, |g k y| ≤ B) :
    ∃ x : ∀ n : ℕ, Fin (n+1) → Ω,
      Tendsto (fun n => average f (x n)) atTop (𝓝 (∫ y, f y ∂samples μ V)) ∧
      ∀ k, Tendsto (fun n => average (g k) (x n)) atTop (𝓝 (∫ y, g k y ∂samples μ U)) := by
  let J : Option K → Type := fun k => match k with | none => V | some _ => U
  letI (k : Option K) : Fintype (J k) := by cases k <;> dsimp only [J] <;> infer_instance
  let h : ∀ k : Option K, (J k → Ω) → ℝ := fun k => by
    cases k with
    | none => exact f
    | some i => exact g i
  have hi : ∀ k, Integrable (h k) (samples μ (J k)) := by
    rintro (_ | k)
    · exact hf
    · exact hg k
  have hb : ∀ k, ∃ B, ∀ y, |h k y| ≤ B := by
    rintro (_ | k)
    · exact bf
    · exact bg k
  obtain ⟨x, hx⟩ := simultaneous h hi hb
  exact ⟨x, hx none, fun k => hx (some k)⟩

variable {X : V → Type} [∀ v, MeasurableSpace (X v)] (ν : ∀ v, Measure (X v))
  [∀ v, IsProbabilityMeasure (ν v)]

def select (θ : U → V) (y : U → ∀ v, X v) : ∀ u, X (θ u) := fun u => y u (θ u)

theorem select_preserving (θ : U → V) :
    MeasurePreserving (select (X := X) θ) (samples (Measure.pi ν) U)
      (Measure.pi (fun u => ν (θ u))) :=
  measurePreserving_pi (fun _ : U => Measure.pi ν) (fun u => ν (θ u))
    (f := fun u y => y (θ u)) (fun u => measurePreserving_eval ν (θ u))

theorem select_integral (θ : U → V) {f : (∀ u, X (θ u)) → ℝ}
    (hf : Integrable f (Measure.pi (fun u => ν (θ u)))) :
    (∫ y, (f ∘ select θ) y ∂samples (Measure.pi ν) U) =
      ∫ x, f x ∂Measure.pi (fun u => ν (θ u)) := by
  have hm := select_preserving ν θ
  have ha := hf.aestronglyMeasurable
  rw [← hm.map_eq] at ha ⊢
  exact (integral_map hm.measurable.aemeasurable ha).symm

theorem typed (θ : K → U → V) (f : (∀ i, X i) → ℝ)
    (g : ∀ k, (∀ u, X (θ k u)) → ℝ)
    (hf : Integrable f (Measure.pi ν)) (bf : ∃ B, ∀ y, |f y| ≤ B)
    (hg : ∀ k, Integrable (g k) (Measure.pi (fun u => ν (θ k u))))
    (bg : ∀ k, ∃ B, ∀ y, |g k y| ≤ B) :
    ∃ x : ∀ n : ℕ, Fin (n+1) → ∀ i, X i,
      Tendsto (fun n => average (f ∘ select (X := X) id) (x n)) atTop
        (𝓝 (∫ y, f y ∂Measure.pi ν)) ∧
      ∀ k, Tendsto (fun n => average (g k ∘ select (X := X) (θ k)) (x n)) atTop
        (𝓝 (∫ y, g k y ∂Measure.pi (fun u => ν (θ k u)))) := by
  have hf' := ((select_preserving ν id).integrable_comp (g := f)
    hf.aestronglyMeasurable).mpr hf
  have hg' (k : K) := ((select_preserving ν (θ k)).integrable_comp
    (hg k).aestronglyMeasurable).mpr (hg k)
  obtain ⟨B, hB⟩ := bf
  choose C hC using bg
  obtain ⟨x, h, h'⟩ := one_and_family _ _ hf' ⟨B, fun _ => hB _⟩ hg'
    (fun k => ⟨C k, fun _ => hC k _⟩)
  erw [select_integral ν id hf] at h
  refine ⟨x, h, fun k => ?_⟩
  have ht := h' k
  erw [select_integral ν (θ k) (hg k)] at ht
  exact ht

end
end ETCore.Sampling
