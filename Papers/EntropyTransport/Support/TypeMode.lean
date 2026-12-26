import Papers.EntropyTransport.Support.Product

open scoped Classical
open ETBase

namespace ETCore
noncomputable section

variable {J Ω Y : Type*} [Fintype J] [Fintype Ω] [Fintype Y]

abbrev CountCode (J Ω : Type*) [Fintype J] := Ω → Fin (Fintype.card J + 1)

def code (w : J → Ω) : CountCode J Ω :=
  fun a => ⟨wordCount w a, Nat.lt_succ_of_le (wordCount_le w a)⟩

omit [Fintype Ω] in
theorem code_eq_iff (v w : J → Ω) :
    code v = code w ↔ ∀ a, wordCount v a = wordCount w a := by
  simp only [funext_iff, code, Fin.ext_iff]

omit [Fintype Ω] in
theorem code_eq_iff_perm (v w : J → Ω) :
    code v = code w ↔ ∃ σ : Equiv.Perm J, w ∘ σ = v := by
  rw [code_eq_iff, ← mem_wordTypeClass_iff_counts, mem_wordTypeClass_iff]

theorem code_card : Fintype.card (CountCode J Ω) =
    (Fintype.card J + 1) ^ Fintype.card Ω := by
  rw [Fintype.card_fun, Fintype.card_fin]

theorem card_code_fiber (w : J → Ω) :
    Fintype.card {v : J → Ω // code v = code w} = Fintype.card (WordTypeClass w) := by
  apply Fintype.card_congr
  exact Equiv.subtypeEquiv (Equiv.refl _) (fun v =>
    (code_eq_iff v w).trans (mem_wordTypeClass_iff_counts w v).symm)

def empirical [Nonempty J] (w : J → Ω) : Law Ω :=
  ⟨empiricalWeight w, empiricalWeight_nonneg w, sum_empiricalWeight w⟩

theorem empirical_push [Nonempty J] (w : J → Ω) (f : Ω → Y) :
    (empirical w).push f = empirical (f ∘ w) :=
  Subtype.ext (empiricalWeight_pushforward w f)

theorem empirical_eq_iff [Nonempty J] (v w : J → Ω) :
    empirical v = empirical w ↔ code v = code w := by
  have hn : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [code_eq_iff, Subtype.ext_iff]
  simp only [empirical, funext_iff, empiricalWeight, div_left_inj' hn, Nat.cast_inj]

namespace Law

def iid (μ : Law Ω) (J : Type*) [Fintype J] : Law (J → Ω) :=
  independent (fun _ : J => μ)

theorem iid_apply (μ : Law Ω) (w : J → Ω) :
    (μ.iid J).val w = ∏ a, μ.val a ^ wordCount w a := by
  change (∏ j, μ.val (w j)) = _
  rw [← Fintype.prod_fiberwise' w μ.val]
  simp only [Finset.prod_const, Finset.card_univ, wordCount]

theorem iid_code_eq (μ : Law Ω) {v w : J → Ω} (h : code v = code w) :
    (μ.iid J).val v = (μ.iid J).val w := by
  rw [iid_apply, iid_apply]
  simp_rw [(code_eq_iff v w).mp h]

def typeLaw (μ : Law Ω) (J : Type*) [Fintype J] : Law (CountCode J Ω) :=
  (μ.iid J).push code

theorem typeLaw_apply (μ : Law Ω) (w : J → Ω) :
    (μ.typeLaw J).val (code w) = Fintype.card (WordTypeClass w) * (μ.iid J).val w := by
  letI : DecidablePred (fun v : J → Ω => code v = code w) :=
    fun _ => Classical.propDecidable _
  change (∑ v, @ite ℝ (code v = code w) (Classical.propDecidable _) ((μ.iid J).val v) 0) = _
  rw [← card_code_fiber, Fintype.card_subtype, ← Finset.sum_filter]
  calc
    _ = ∑ _v ∈ Finset.univ.filter (fun v => code v = code w), (μ.iid J).val w :=
      Finset.sum_congr rfl fun _ hv => μ.iid_code_eq (Finset.mem_filter.mp hv).2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Law

theorem factorial_mode (a b : ℕ) :
    a ^ b * a.factorial ≤ a ^ a * b.factorial := by
  rcases le_total a b with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← Nat.factorial_mul_ascFactorial, mul_assoc, mul_comm (a ^ k)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (Nat.le_succ a) k).trans (Nat.pow_succ_le_ascFactorial _ _)))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [← Nat.factorial_mul_ascFactorial, pow_add, mul_assoc, mul_comm ((b + k) ^ k)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add _ _))

private theorem multinomial_mode (w v : J → Ω) :
    Fintype.card (WordTypeClass v) * (∏ a, wordCount w a ^ wordCount v a) ≤
      Fintype.card (WordTypeClass w) * (∏ a, wordCount w a ^ wordCount w a) := by
  let d (u : J → Ω) := ∏ a, (wordCount u a).factorial
  let m (u : J → Ω) := ∏ a, wordCount w a ^ wordCount u a
  have hd : 0 < d w := Finset.prod_pos fun _ _ => Nat.factorial_pos _
  have hm : m v * d w ≤ m w * d v := by
    unfold m d
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' fun a _ => factorial_mode _ _
  change _ * m v ≤ _ * m w
  apply le_of_mul_le_mul_right _ hd
  calc
    _ = Fintype.card (WordTypeClass v) * (m v * d w) := mul_assoc _ _ _
    _ ≤ Fintype.card (WordTypeClass v) * (m w * d v) := Nat.mul_le_mul_left _ hm
    _ = (Fintype.card (WordTypeClass v) * d v) * m w := by ac_rfl
    _ = (Fintype.card (WordTypeClass w) * d w) * m w := by
      unfold d
      rw [typeClass_card_mul_factorials, typeClass_card_mul_factorials]
    _ = _ := by ac_rfl

theorem iid_empirical_apply [Nonempty J] (w v : J → Ω) :
    ((empirical w).iid J).val v =
      (∏ a, (wordCount w a : ℝ) ^ wordCount v a) / (Fintype.card J : ℝ) ^ Fintype.card J := by
  rw [Law.iid_apply]
  simp only [empirical, empiricalWeight, div_pow, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, sum_wordCount]

theorem empirical_mode [Nonempty J] (w : J → Ω) (c : CountCode J Ω) :
    ((empirical w).typeLaw J).val c ≤ ((empirical w).typeLaw J).val (code w) := by
  by_cases hc : 0 < ((empirical w).typeLaw J).val c
  · obtain ⟨v, rfl, _⟩ := (((empirical w).iid J).push_apply_pos_iff code c).mp hc
    rw [Law.typeLaw_apply, Law.typeLaw_apply, iid_empirical_apply, iid_empirical_apply,
      ← mul_div_assoc, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast multinomial_mode w v
  · exact (not_lt.mp hc).trans (((empirical w).typeLaw J).nonneg _)

theorem empirical_mass_bounds [Nonempty J] (w : J → Ω) :
    1 ≤ ((Fintype.card J : ℝ) + 1) ^ Fintype.card Ω *
      ((empirical w).typeLaw J).val (code w) ∧
    ((empirical w).typeLaw J).val (code w) ≤ 1 := by
  let r := (empirical w).typeLaw J
  refine ⟨?_, probabilityWeight_le_one r.nonneg r.mass _⟩
  have h := Finset.sum_le_sum (s := Finset.univ) (fun c _ => empirical_mode w c)
  rw [Law.mass, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, code_card] at h
  push_cast at h
  exact h

end
end ETCore
