import Papers.EntropyTransport.Support.Gibbs

open scoped Classical
open ETBase

namespace ETCore.Law
noncomputable section
variable {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]

theorem push_congr (p : Law X) {f g : X → Y}
    (h : ∀ x, p.val x ≠ 0 → f x = g x) : p.push f = p.push g :=
  Subtype.ext (finitePushforward_eq_of_agree_on_support p.val f g h)

theorem entropy_as_log (p : Law X) : p.entropy = -p.expect (fun x => Real.log (p.val x)) := by
  have h := kl_eq (p := p) (q := p) (fun _ => id)
  rw [kl_self] at h
  linarith

private def weight (p : Law X) (q : Law Y) (f : X → S) (g : Y → S) (z : X × Y) : ℝ :=
  p.val z.1 * conditionalWeight q.val g (f z.1) z.2

variable {p : Law X} {q : Law Y} {f : X → S} {g : Y → S}

private theorem sum_weight (h : p.push f = q.push g) (x : X) :
    ∑ y, weight p q f g (x,y) = p.val x := by
  simp only [weight, ← Finset.mul_sum]
  by_cases hx : p.val x = 0
  · rw [hx, zero_mul]
  have hp := (p.push_apply_pos_iff f (f x)).mpr ⟨x, rfl, (p.nonneg x).lt_of_ne (Ne.symm hx)⟩
  rw [h] at hp
  rw [conditionalWeight_sum g _ hp.ne', mul_one]

private theorem swap_weight (h : p.push f = q.push g) (x : X) (y : Y) :
    weight p q f g (x,y) = weight q p g f (y,x) := by
  by_cases e : f x = g y
  · have he : finitePushforward p.val f (g y) = finitePushforward q.val g (g y) :=
      congrArg (fun r : Law S => r.val (g y)) h
    simp only [weight, conditionalWeight, e, he, if_true]
    ring
  · simp [weight, conditionalWeight, e, Ne.symm e]

def glue (h : p.push f = q.push g) : Law (X × Y) :=
  ⟨weight p q f g, fun z => mul_nonneg (p.nonneg _) (conditionalWeight_nonneg q.nonneg _ _ _),
    by rw [Fintype.sum_prod_type]; simp only [sum_weight h, mass]⟩

theorem glue_fst (h : p.push f = q.push g) : (glue h).push Prod.fst = p := by
  apply Subtype.ext
  funext x
  change finitePushforward (weight p q f g) Prod.fst x = p.val x
  simp only [finitePushforward, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · simpa only [if_true] using sum_weight h x
  · intro a _ ha
    simp [ha]
  · simp

theorem glue_snd (h : p.push f = q.push g) : (glue h).push Prod.snd = q := by
  apply Subtype.ext
  funext y
  change finitePushforward (weight p q f g) Prod.snd y = q.val y
  simp only [finitePushforward, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single y]
  · simp only [if_true, swap_weight h]
    exact sum_weight h.symm y
  · intro b _ hb
    simp [hb]
  · simp

theorem glue_agree (h : p.push f = q.push g) (z : X × Y) (hz : (glue h).val z ≠ 0) :
    f z.1 = g z.2 := by
  by_contra he
  apply hz
  change weight p q f g z = 0
  simp [weight, conditionalWeight, Ne.symm he]

private theorem log_glue (h : p.push f = q.push g) (z : X × Y) (hz : (glue h).val z ≠ 0) :
    Real.log ((glue h).val z) = Real.log (p.val z.1) + Real.log (q.val z.2) -
      Real.log ((p.push f).val (f z.1)) := by
  have he : (glue h).val z = p.val z.1 * q.val z.2 / (p.push f).val (f z.1) := by
    rw [h, mul_div_assoc]
    exact congrArg (p.val z.1 * ·) (congrArg (· / (q.push g).val (f z.1))
      (if_pos (glue_agree h z hz).symm : (if g z.2 = f z.1 then q.val z.2 else 0) = _))
  rw [he] at hz ⊢
  obtain ⟨hn, hd⟩ := div_ne_zero_iff.mp hz
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hn
  rw [Real.log_div hn hd, Real.log_mul hx hy]

theorem glue_entropy (h : p.push f = q.push g) :
    (glue h).entropy = p.entropy + q.entropy - (p.push f).entropy := by
  rw [entropy_as_log, entropy_as_log p, entropy_as_log q, entropy_as_log (p.push f),
    expect_congr _ (log_glue h), expect_sub, expect_add]
  have a (u : X → ℝ) : (glue h).expect (fun z => u z.1) = p.expect u :=
    ((glue h).expect_push Prod.fst u).symm.trans (by rw [glue_fst h])
  have b (u : Y → ℝ) : (glue h).expect (fun z => u z.2) = q.expect u :=
    ((glue h).expect_push Prod.snd u).symm.trans (by rw [glue_snd h])
  rw [a (fun x => Real.log (p.val x)), b (fun y => Real.log (q.val y)),
    a (fun x => Real.log ((p.push f).val (f x))), expect_push]
  simp only [Function.comp_def]
  ring

end
end ETCore.Law
