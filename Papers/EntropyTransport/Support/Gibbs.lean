import Papers.EntropyTransport.Support.Divergence

open scoped Classical
open ETBase

namespace ETCore.Law
noncomputable section

variable {Ω : Type*} [Fintype Ω]

theorem expect_const (p : Law Ω) (c : ℝ) : p.expect (fun _ => c) = c :=
  finiteExpectation_const _ p.mass c

theorem expect_add (p : Law Ω) (f g : Ω → ℝ) :
    p.expect (fun x => f x + g x) = p.expect f + p.expect g :=
  finiteExpectation_add _ _ _

theorem expect_sub (p : Law Ω) (f g : Ω → ℝ) :
    p.expect (fun x => f x - g x) = p.expect f - p.expect g := by
  simp only [expect, finiteExpectation, mul_sub, Finset.sum_sub_distrib]

theorem expect_sum {I : Type*} [Fintype I] (p : Law Ω) (f : I → Ω → ℝ) :
    p.expect (fun x => ∑ i, f i x) = ∑ i, p.expect (f i) :=
  finiteExpectation_sum _ _

theorem expect_congr (p : Law Ω) {f g : Ω → ℝ}
    (h : ∀ x, p.val x ≠ 0 → f x = g x) : p.expect f = p.expect g := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : p.val x = 0
  · simp [hx]
  · rw [h x hx]

theorem expect_pos (p : Law Ω) {A : Ω → ℝ} (hA : ∀ x, 0 < A x) : 0 < p.expect A := by
  obtain ⟨x, hx⟩ := p.exists_pos
  exact (Finset.sum_pos_iff_of_nonneg (fun y _ => mul_nonneg (p.nonneg y) (hA y).le)).mpr
    ⟨x, Finset.mem_univ _, mul_pos hx (hA x)⟩

def gibbs (μ : Law Ω) (A : Ω → ℝ) (hA : ∀ x, 0 ≤ A x) (hZ : 0 < μ.expect A) :
    Law Ω :=
  ⟨fun x => μ.val x * A x / μ.expect A,
    fun x => div_nonneg (mul_nonneg (μ.nonneg x) (hA x)) hZ.le,
    by rw [← Finset.sum_div]; exact div_self hZ.ne'⟩

variable {μ p : Law Ω} {A : Ω → ℝ} {hA : ∀ x, 0 ≤ A x} {hZ : 0 < μ.expect A}

theorem gibbs_zero_iff (x : Ω) :
    (μ.gibbs A hA hZ).val x = 0 ↔ μ.val x = 0 ∨ A x = 0 := by
  simp [gibbs, div_eq_zero_iff, hZ.ne', mul_eq_zero]

theorem supported_gibbs_iff :
    p.Supported (μ.gibbs A hA hZ) ↔ p.Supported μ ∧ (∀ x, A x = 0 → p.val x = 0) := by
  simp only [Supported, gibbs_zero_iff, or_imp, forall_and]

theorem gibbs_positive (hμ : μ.Positive) (ha : ∀ x, 0 < A x) :
    (μ.gibbs A hA hZ).Positive :=
  fun x => div_pos (mul_pos (hμ x) (ha x)) hZ

theorem gibbs_identity_of_supported (hp : p.Supported (μ.gibbs A hA hZ)) :
    Real.log (μ.expect A) =
      p.expect (fun x => Real.log (A x)) - p.kl μ + p.kl (μ.gibbs A hA hZ) := by
  obtain ⟨hm, ha⟩ := supported_gibbs_iff.mp hp
  have he : p.expect (fun x => Real.log ((μ.gibbs A hA hZ).val x)) =
      p.expect (fun x => Real.log (μ.val x)) + p.expect (fun x => Real.log (A x)) -
        Real.log (μ.expect A) := by
    rw [← expect_add, ← p.expect_const (Real.log (μ.expect A)), ← expect_sub]
    apply expect_congr
    intro x hx
    have hm' : μ.val x ≠ 0 := fun e => hx (hm x e)
    have ha' : A x ≠ 0 := fun e => hx (ha x e)
    exact (Real.log_div (mul_ne_zero hm' ha') hZ.ne').trans
      (congrArg (fun z => z - Real.log (μ.expect A)) (Real.log_mul hm' ha'))
  rw [kl_eq hm, kl_eq hp, he]
  ring

theorem gibbs_identity (hμ : μ.Positive) (ha : ∀ x, 0 < A x) (p : Law Ω) :
    Real.log (μ.expect A) =
      p.expect (fun x => Real.log (A x)) - p.kl μ +
        p.kl (μ.gibbs A (fun x => (ha x).le) (μ.expect_pos ha)) :=
  gibbs_identity_of_supported ((gibbs_positive hμ ha).supports p)

theorem gibbs_value (μ : Law Ω) (A : Ω → ℝ) (hA : ∀ x, 0 ≤ A x) (hZ : 0 < μ.expect A) :
    Real.log (μ.expect A) =
      (μ.gibbs A hA hZ).expect (fun x => Real.log (A x)) - (μ.gibbs A hA hZ).kl μ := by
  have h : (μ.gibbs A hA hZ).Supported (μ.gibbs A hA hZ) := fun _ => id
  simpa only [kl_self, add_zero] using gibbs_identity_of_supported h

theorem gibbs_optimal (hp : p.Supported (μ.gibbs A hA hZ)) :
    p.expect (fun x => Real.log (A x)) - p.kl μ ≤ Real.log (μ.expect A) ∧
    (p.expect (fun x => Real.log (A x)) - p.kl μ = Real.log (μ.expect A) ↔
      p = μ.gibbs A hA hZ) := by
  rw [gibbs_identity_of_supported hp, ← kl_eq_zero_iff hp]
  exact ⟨le_add_of_nonneg_right (kl_nonneg hp), by simp⟩

theorem gibbs_unique (hμ : μ.Positive) (ha : ∀ x, 0 < A x) :
    ∃! p : Law Ω, p.expect (fun x => Real.log (A x)) - p.kl μ = Real.log (μ.expect A) := by
  let q := μ.gibbs A (fun x => (ha x).le) (μ.expect_pos ha)
  have hq : q.Positive := gibbs_positive hμ ha
  exact ⟨q, (gibbs_value _ _ _ _).symm, fun p hp =>
    (gibbs_optimal (hq.supports p)).2.mp hp⟩

theorem gibbs_kl_gap (hp : p.Supported (μ.gibbs A hA hZ))
    (he : p.expect (fun x => Real.log (A x)) =
      (μ.gibbs A hA hZ).expect (fun x => Real.log (A x))) :
    p.kl μ - (μ.gibbs A hA hZ).kl μ = p.kl (μ.gibbs A hA hZ) := by
  linarith only [he, gibbs_identity_of_supported hp, gibbs_value μ A hA hZ]

end
end ETCore.Law
