import Papers.EntropyTransport.Support.Rounding
import Papers.EntropyTransport.Support.UniformFiniteLaws

open scoped Classical Topology
open Filter ETBase

namespace ETCore.Law
noncomputable section

variable {Ω Y : Type*} [Fintype Ω] [Fintype Y]

def RationalAtoms (p : Law Ω) : Prop := ∀ x, ∃ r : ℚ, (r : ℝ) = p.val x

def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : Law Ω :=
  ⟨uniformFiniteWeight Ω, fun x => (uniformFiniteWeight_pos x).le, uniformFiniteWeight_sum⟩

theorem uniform_entropy [Nonempty Ω] : (uniform Ω).entropy = Real.log (Fintype.card Ω) :=
  uniformFiniteWeight_entropy

theorem uniform_push_rational [Nonempty Ω] (f : Ω → Y) :
    ((uniform Ω).push f).RationalAtoms := by
  intro y
  refine ⟨(finiteFiberCount f y : ℚ) / Fintype.card Ω, ?_⟩
  push_cast
  exact (finitePushforward_uniform f y).symm

theorem RationalAtoms.common_denominator {p : Law Ω} (h : p.RationalAtoms) :
    ∃ d : ℕ, 0 < d ∧ ∀ x, ∃ k : ℕ, (k : ℝ) = d * p.val x := by
  choose r hr using h
  let d := ∏ x, (r x).den
  refine ⟨d, Finset.prod_pos fun x _ => (r x).den_pos, ?_⟩
  intro x
  have hq : 0 ≤ r x := by
    have he := p.nonneg x
    rw [← hr] at he
    exact_mod_cast he
  have hn : 0 ≤ (r x).num := Rat.num_nonneg.mpr hq
  have hc : ((r x).num.toNat : ℝ) = ((r x).num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn
  obtain ⟨a, ha⟩ := (Finset.dvd_prod_of_mem (fun i => (r i).den) (Finset.mem_univ x) :
    (r x).den ∣ d)
  refine ⟨a * (r x).num.toNat, ?_⟩
  rw [Nat.cast_mul, hc, show d = (r x).den * a from ha, ← hr, Rat.cast_def, Nat.cast_mul]
  have hd : ((r x).den : ℝ) ≠ 0 := by exact_mod_cast (r x).den_ne_zero
  field_simp

theorem exists_empirical_of_counts (p : Law Ω) (n : ℕ) [NeZero n]
    (h : ∀ x, ∃ k : ℕ, (k : ℝ) = n * p.val x) :
    ∃ w : Fin n → Ω, empirical w = p := by
  choose k hk using h
  have hs : ∑ x, k x = n := by
    have he : ∑ x, (k x : ℝ) = n := by
      simp_rw [hk]
      rw [← Finset.mul_sum, p.mass, mul_one]
    exact_mod_cast he
  obtain ⟨w, hw⟩ := exists_word_counts k hs
  refine ⟨w, Subtype.ext (funext fun x => ?_)⟩
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [empirical, empiricalWeight, Fintype.card_fin, hw, hk, mul_div_cancel_left₀ _ hn]

theorem RationalAtoms.exact_lengths {p : Law Ω} (h : p.RationalAtoms) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, [NeZero n] → d ∣ n → ∃ w : Fin n → Ω, empirical w = p := by
  obtain ⟨d, hd, hk⟩ := h.common_denominator
  refine ⟨d, hd, ?_⟩
  intro n _ hdn
  apply exists_empirical_of_counts
  intro x
  obtain ⟨k, h⟩ := hk x
  obtain ⟨b, hb⟩ := hdn
  refine ⟨b * k, ?_⟩
  rw [Nat.cast_mul, h, hb, Nat.cast_mul]
  ring

end
end ETCore.Law
