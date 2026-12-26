import Papers.EntropyTransport.Support.LoadDefect
import Papers.EntropyTransport.Support.Orbits

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore Filter ETBase
open scoped Topology
namespace Pins
variable {V : Type} [Fintype V] {H : SimpleGraph V} {w : Law (H →g H)}

def pin (A : Factors H (fun _ => V)) (i j : V) (P : V × V → ℝ) : ℝ :=
  ∑ x : V → V, A.weight x * P (x i, x j)

theorem gibbs_pair (hw : Certificate w 1) (hH : ∀ i, ∃ j, H.Adj i j)
    (φ : w.Atoms) {i j : V} (hij : H.Adj i j)
    {A : Factors H (fun _ => V)} (ha : A.Positive) (h1 : A.Plain)
    (hp : ∀ ψ : H →g H, A.pull ψ = A) {μ : Law V} (hμ : μ.Positive) :
    let p := A.gibbsLaw ha (fun _ => μ)
    p.pair i j = p.pair (φ.val i) (φ.val j) := by
  intro p
  have hz : w.expect (A.logGap (fun _ => μ) 1) = 0 := by
    refine (w.expect_congr (g := fun _ => 0) ?_).trans (w.expect_const 0)
    intro ψ _
    change Real.log ((A.pull ψ).partition (fun _ => μ)) -
      1 * Real.log (A.partition (fun _ => μ)) = 0
    rw [hp ψ,one_mul,sub_self]
  have hr := Factors.balanced_equality hw (by rw [one_mul]) hH hH ha h1
    (μ := fun _ => μ) (fun _ => hμ) hz
  have hm := EdgeTables.mem_extensions.mp (hr.1 φ).1 i j hij
  have he (B : Factors H (fun _ => V)) (hb : B.Positive) (e : B = A) :
      B.gibbsLaw hb (fun _ => μ) = p := by subst B; rfl
  change ((A.pull φ.val).gibbsLaw (ha.pull φ.val) (fun _ => μ)).pair i j =
    p.pair (φ.val i) (φ.val j) at hm
  rwa [he _ _ (hp φ.val)] at hm

theorem pin_pos (hw : Certificate w 1) (hH : ∀ i, ∃ j, H.Adj i j)
    (φ : w.Atoms) {i j : V} (hij : H.Adj i j)
    {A : Factors H (fun _ => V)} (ha : A.Positive) (h1 : A.Plain)
    (hp : ∀ ψ : H →g H, A.pull ψ = A) (P : V × V → ℝ) :
    pin A i j P = pin A (φ.val i) (φ.val j) P := by
  letI : Nonempty V := ⟨i⟩
  let μ : V → Law V := fun _ => Law.uniform V
  let p := A.gibbsLaw ha μ
  let c := (Fintype.card V : ℝ)⁻¹ ^ Fintype.card V / A.partition μ
  have hc : 0 < c := div_pos (pow_pos (inv_pos.mpr (by positivity)) _) (ha.partition μ)
  have he (a b : V) : (p.pair a b).expect P = c * pin A a b P := by
    rw [Law.pair,Law.expect_push,pin,Finset.mul_sum]
    unfold Law.expect finiteExpectation
    refine Finset.sum_congr rfl fun x _ => ?_
    change ((Law.independent μ).val x * A.weight x / A.partition μ) * P (x a, x b) =
      c * (A.weight x * P (x a, x b))
    have hu : (Law.independent μ).val x = (Fintype.card V : ℝ)⁻¹ ^ Fintype.card V := by
      simp only [Law.independent_apply,μ,Law.uniform,uniformFiniteWeight,
        Finset.prod_const,Finset.card_univ,one_div]
    rw [hu]; unfold c; ring
  have hm : p.pair i j = p.pair (φ.val i) (φ.val j) :=
    gibbs_pair hw hH φ hij ha h1 hp (μ := Law.uniform V) uniformFiniteWeight_pos
  apply mul_left_cancel₀ hc.ne'
  rw [← he,← he,hm]

theorem pin_limit {A : Factors H (fun _ => V)} (ha : A.Nonnegative)
    (i j : V) (P : V × V → ℝ) : Tendsto (fun t => pin (A.regularize t) i j P)
      (𝓝[>] 0) (𝓝 (pin A i j P)) := by
  have hl (a : ℝ) (h : 0 ≤ a) : Tendsto (fun t => max a t) (𝓝[>] 0) (𝓝 a) := by
    simpa only [max_eq_left h] using (tendsto_const_nhds (x := a)).max
      (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  unfold pin
  refine tendsto_finsetSum _ fun x _ => Tendsto.mul ?_ tendsto_const_nhds
  unfold Factors.weight
  refine Tendsto.mul (tendsto_finsetProd _ fun i _ => hl _ (ha.1 i _)) ?_
  exact tendsto_finsetProd _ fun e _ => hl _ (ha.2 e.src e.dst e.adj _ _)

theorem pin_adj (hw : Certificate w 1) (hH : ∀ i, ∃ j, H.Adj i j)
    (φ : w.Atoms) {i j : V} (hij : H.Adj i j) (K : SimpleGraph V) (P : V × V → ℝ) :
    pin (Factors.adjacency H K) i j P =
    pin (Factors.adjacency H K) (φ.val i) (φ.val j) P := by
  obtain ⟨hn,hb⟩ := Factors.adjacency_bounds H K
  refine tendsto_nhds_unique_of_eventuallyEq (pin_limit hn i j P)
    (pin_limit hn (φ.val i) (φ.val j) P) ?_
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with t ht ht'
  have h1 : (Factors.adjacency H K).Plain := fun _ _ => rfl
  exact pin_pos hw hH φ hij ((Factors.adjacency H K).regularize_pos ht)
    (Factors.regularize_test h1 hb ht ht'.le).1 (fun _ => rfl) P

end Pins

#print axioms Pins.gibbs_pair
#print axioms Pins.pin_pos
#print axioms Pins.pin_limit
#print axioms Pins.pin_adj
end
end EntropyTransport
