import Papers.EntropyTransport.Support.PointwiseSufficiency
import Papers.EntropyTransport.Support.TaggedHost

open scoped Classical
open ETBase

namespace ETCore
noncomputable section

variable {I U J Ω : Type} [Fintype I] [Fintype U] [Fintype J] [Nonempty J] [Fintype Ω]
variable {X : I → Type} [∀ i, Fintype (X i)] {F : SimpleGraph U} {G : SimpleGraph I}

theorem card_empirical_le (J : Type) [Fintype J] [Nonempty J] {S : Set (Law Ω)}
    {m : ℝ} (h : ∀ p ∈ S, p.entropy ≤ m) :
    (Fintype.card {v : J → Ω // empirical v ∈ S} : ℝ) ≤
      ((Fintype.card J : ℝ) + 1) ^ Fintype.card Ω * Real.exp (Fintype.card J * m) := by
  let f : {v : J → Ω // empirical v ∈ S} → CountCode J Ω := fun v => code v.val
  have hb (c : CountCode J Ω) : (Fintype.card {v // f v = c} : ℝ) ≤
      Real.exp (Fintype.card J * m) := by
    cases isEmpty_or_nonempty {v // f v = c} with
    | inl he => rw [Fintype.card_eq_zero, Nat.cast_zero]; exact (Real.exp_pos _).le
    | inr hn =>
      obtain ⟨⟨v, rfl⟩⟩ := hn
      let g : {u // f u = f v} → {u : J → Ω // code u = code v.val} :=
        fun u => ⟨u.val.val, u.property⟩
      have hg : Function.Injective g := fun _ _ he =>
        Subtype.ext (Subtype.ext (congrArg (fun z : {u : J → Ω // code u = code v.val} =>
          z.val) he))
      have hc := Fintype.card_le_of_injective _ hg
      rw [card_code_fiber] at hc
      refine (Nat.cast_le.mpr hc).trans ((type_card_bounds v.val).2.trans ?_)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h _ v.property) (by positivity))
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma, Nat.cast_sum]
  refine (Finset.sum_le_sum (fun c _ => hb c)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, code_card]
  push_cast
  rfl

namespace Tagged

theorem order_upper [Nonempty I] (w : J → ∀ i, X i) :
    (Fintype.card (Tagged w) : ℝ) ≤
      Fintype.card I * Real.exp (Fintype.card J * (empirical w).maxSingle) := by
  rw [Fintype.card_sigma, Nat.cast_sum]
  have hi (i : I) : (Fintype.card (WordTypeClass (fun t => w t i)) : ℝ) ≤
      Real.exp (Fintype.card J * (empirical w).maxSingle) := by
    refine (type_card_bounds _).2.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    have he := (empirical w).single_le_max i
    rw [Law.single, empirical_push] at he
    exact he
  refine (Finset.sum_le_sum (fun i _ => hi i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [∀ i, Fintype (X i)] [Fintype I] [Fintype J] [Nonempty J] in
theorem nonempty [Nonempty I] (w : J → ∀ i, X i) : Nonempty (Tagged w) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨⟨i, ⟨fun t => w t i, MulAction.mem_orbit_self _⟩⟩⟩

theorem log_order_upper [Nonempty I] (w : J → ∀ i, X i) :
    Real.log (Fintype.card (Tagged w)) ≤
      Real.log (Fintype.card I) + Fintype.card J * (empirical w).maxSingle := by
  letI := nonempty w
  have h := Real.log_le_log (by exact_mod_cast Fintype.card_pos) (order_upper w)
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp] at h
  exact h

theorem log_target_lower (G : SimpleGraph I) (w : J → ∀ i, X i) :
    Fintype.card J * (empirical w).entropy -
      Fintype.card (∀ i, X i) * Real.log ((Fintype.card J : ℝ) + 1) ≤
        Real.log (homCount G (graph G w)) := by
  have h := Real.log_le_log (div_pos (Real.exp_pos _) (by positivity))
    ((type_card_bounds w).1.trans (Nat.cast_le.mpr (lower G w)))
  rw [Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp, Real.log_pow] at h
  exact h

def alphabetBudget (F : SimpleGraph U) (G : SimpleGraph I) (X : I → Type)
    [∀ i, Fintype (X i)] : ℕ := ∑ φ : F →g G, Fintype.card (∀ u, X (φ u))

theorem source_upper (F : SimpleGraph U) (G : SimpleGraph I) (w : J → ∀ i, X i)
    {m : ℝ} (hm : ∀ φ : F →g G, (((empirical w).tables G).pull φ).maxEntropy ≤ m) :
    (homCount F (graph G w) : ℝ) ≤ Fintype.card (F →g G) *
      (((Fintype.card J : ℝ) + 1) ^ alphabetBudget F G X * Real.exp (Fintype.card J * m)) := by
  refine (Nat.cast_le.mpr (upper F G w)).trans ?_
  rw [Nat.cast_sum, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro φ _
  refine (card_empirical_le J (S := (((empirical w).tables G).pull φ).extensions)
    (m := m) (fun _ hp => (EdgeTables.entropy_le hp).trans (hm φ))).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply pow_le_pow_right₀ (by simp)
  exact Finset.single_le_sum (f := fun ψ : F →g G => Fintype.card (∀ u, X (ψ u)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ φ)

theorem log_source_upper (F : SimpleGraph U) (G : SimpleGraph I) (w : J → ∀ i, X i)
    [Nonempty (F →g G)]
    {m : ℝ} (hm : ∀ φ : F →g G, (((empirical w).tables G).pull φ).maxEntropy ≤ m) :
    Real.log (homCount F (graph G w)) ≤ Real.log (Fintype.card (F →g G)) +
      (alphabetBudget F G X * Real.log ((Fintype.card J : ℝ) + 1) + Fintype.card J * m) := by
  have hp : 0 < (homCount F (graph G w) : ℝ) := by
    obtain ⟨φ⟩ := ‹Nonempty (F →g G)›
    obtain ⟨v⟩ := (inferInstance : Nonempty (WordTypeClass w))
    exact Nat.cast_pos.mpr ((homCount_pos_iff _ _).mpr ⟨(select G v).comp φ⟩)
  have h := Real.log_le_log hp (source_upper F G w hm)
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp] at h
  exact h

end Tagged
end
end ETCore
