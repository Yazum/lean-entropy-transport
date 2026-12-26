import Papers.EntropyTransport.Support.TypeEvents
import Papers.EntropyTransport.Support.Rounding
import Papers.EntropyTransport.Support.Extension

open scoped Classical Topology
open Filter

namespace ETCore
noncomputable section

theorem Law.exists_round_sequence {Ω : Type*} [Fintype Ω] (p : Law Ω) :
    ∃ w : ∀ n : ℕ, Fin (n+1) → Ω,
      Tendsto (fun n => empirical (w n)) atTop (𝓝 p) ∧
      ∀ᶠ n in atTop, (empirical (w n)).l1 p ≤ tolerance (n+1) := by
  choose w hw using fun n : ℕ => p.exists_empirical_l1 (n+1)
  have he : ∀ᶠ n in atTop, (empirical (w n)).l1 p ≤ tolerance (n+1) := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_rounding_le (Fintype.card Ω))]
      with n hn
    exact (hw n).trans hn
  refine ⟨w, ?_, he⟩
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  intro a
  rw [tendsto_iff_dist_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tolerance_tendsto.comp (tendsto_add_atTop_nat 1))
  · exact Eventually.of_forall fun n => dist_nonneg
  · filter_upwards [he] with n hn
    rw [Real.dist_eq]
    exact ((empirical (w n)).abs_le_l1 p a).trans hn

namespace EdgeTables

variable {I : Type*} [Fintype I] {X : I → Type*} [∀ i, Fintype (X i)]
variable {G : SimpleGraph I} {β : EdgeTables G X} {μ : ∀ i, Law (X i)}

def accepts (β : EdgeTables G X) (n : ℕ) (q : Joint X) : Prop :=
  ∀ i j (h : G.Adj i j), (q.pair i j).l1 (β i j h) ≤ tolerance n

theorem accepts_of_l1 {p q : Joint X} (hp : p ∈ β.extensions) {n : ℕ}
    (hq : q.l1 p ≤ tolerance n) : β.accepts n q := by
  intro i j h
  rw [← mem_extensions.mp hp i j h]
  exact (q.l1_push p (fun x => (x i, x j))).trans hq

def discrepancy (β : EdgeTables G X) (q : Joint X) : ℝ :=
  ∑ e : G.Dart, (q.pair e.fst e.snd).l1 (β e.fst e.snd e.adj)

theorem continuous_discrepancy (β : EdgeTables G X) : Continuous β.discrepancy := by
  exact continuous_finsetSum _ fun e _ =>
    (Law.continuous_l1 _).comp (Law.continuous_pair e.fst e.snd)

theorem discrepancy_pos {p : Joint X} (hp : p ∉ β.extensions) : 0 < β.discrepancy p := by
  rw [mem_extensions] at hp
  push Not at hp
  obtain ⟨i, j, h, hn⟩ := hp
  have he : 0 < (p.pair i j).l1 (β i j h) :=
    (Law.l1_nonneg _ _).lt_of_ne (Ne.symm (mt Law.l1_eq_zero.mp hn))
  exact (Finset.sum_pos_iff_of_nonneg (fun _ _ => Law.l1_nonneg _ _)).mpr
    ⟨⟨(i,j), h⟩, Finset.mem_univ _, he⟩

theorem accepts.discrepancy_le {n : ℕ} {q : Joint X} (h : β.accepts n q) :
    β.discrepancy q ≤ Fintype.card G.Dart * tolerance n := by
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun e : G.Dart => fun _ => h _ _ e.adj)
  simpa only [discrepancy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hb

theorem eventually_cost_lower (hμ : ∀ i, (μ i).Positive) {a : ℝ} (ha : a < β.cost μ) :
    ∀ᶠ n in atTop, ∀ p, β.accepts n p → a < p.kl (Law.independent μ) := by
  let S := {p : Joint X | p.kl (Law.independent μ) ≤ a}
  have hs : IsCompact S :=
    (isClosed_le (Law.continuous_kl (Law.independent_positive hμ)) continuous_const).isCompact
  have hp (p) (h : p ∈ S) : 0 < β.discrepancy p := by
    apply discrepancy_pos
    intro he
    exact ha.not_ge ((cost_le he hμ).trans h)
  obtain ⟨b, hb, hmin⟩ := hs.exists_forall_le' β.continuous_discrepancy.continuousOn hp
  have ht := tolerance_tendsto.const_mul (Fintype.card G.Dart : ℝ)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hb)] with n hn
  intro p he
  by_contra! hc
  exact (not_le_of_gt hn) ((hmin p hc).trans he.discrepancy_le)

def discreteCost (β : EdgeTables G X) (μ : ∀ i, Law (X i)) (n : ℕ) : ℝ :=
  acceptedCost (Law.independent μ) (Fin (n+1)) (β.accepts (n+1))

theorem Compatible.round_minimizer (h : β.Compatible) (hμ : ∀ i, (μ i).Positive) :
    ∃ w : ∀ n : ℕ, Fin (n+1) → (∀ i, X i),
      Tendsto (fun n => (empirical (w n)).kl (Law.independent μ)) atTop (𝓝 (β.cost μ)) ∧
      ∀ᶠ n in atTop, β.accepts (n+1) (empirical (w n)) := by
  obtain ⟨p, hp, hcost, _⟩ := h.cost_attained hμ
  obtain ⟨w, hw, he⟩ := p.exists_round_sequence
  refine ⟨w, ?_, he.mono fun _ hn => accepts_of_l1 hp hn⟩
  rw [← hcost]
  exact ((Law.continuous_kl (Law.independent_positive hμ)).tendsto p).comp hw

theorem Compatible.discreteCost_tendsto (h : β.Compatible) (hμ : ∀ i, (μ i).Positive) :
    Tendsto (β.discreteCost μ) atTop (𝓝 (β.cost μ)) := by
  obtain ⟨w, hw, he⟩ := h.round_minimizer hμ
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [he, (tendsto_add_atTop_nat 1).eventually (eventually_cost_lower hμ ha)]
      with n hn hl
    obtain ⟨v, hv, hv', _⟩ := acceptedCost_attained (Law.independent μ)
      (D := β.accepts (n+1)) ⟨w n, hn⟩
    exact (hl _ hv).trans_eq hv'
  · intro b hb
    filter_upwards [he, hw.eventually (gt_mem_nhds hb)] with n hn hu
    obtain ⟨v, _, hv', hm⟩ := acceptedCost_attained (Law.independent μ)
      (D := β.accepts (n+1)) ⟨w n, hn⟩
    exact hv'.symm.le.trans_lt ((hm (w n) hn).trans_lt hu)

def columnMass (β : EdgeTables G X) (μ : ∀ i, Law (X i)) (n : ℕ) : ℝ :=
  acceptedMass (Law.independent μ) (Fin (n+1)) (β.accepts (n+1))

theorem Compatible.column_bounds (h : β.Compatible) (hμ : ∀ i, (μ i).Positive) :
    ∀ᶠ n in atTop, 0 < β.columnMass μ n ∧
      β.discreteCost μ n - typeError (Fintype.card (∀ i, X i)) (n+1) ≤
        -Real.log (β.columnMass μ n) / ((n+1 : ℕ) : ℝ) ∧
      -Real.log (β.columnMass μ n) / ((n+1 : ℕ) : ℝ) ≤
        β.discreteCost μ n + typeError (Fintype.card (∀ i, X i)) (n+1) := by
  obtain ⟨w, _, he⟩ := h.round_minimizer hμ
  filter_upwards [he] with n hn
  simpa only [Fintype.card_fin, discreteCost, columnMass] using
    acceptedMass_log_bounds (Law.independent_positive hμ) (D := β.accepts (n+1)) ⟨w n, hn⟩

theorem Compatible.column_rate (h : β.Compatible) (hμ : ∀ i, (μ i).Positive) :
    Tendsto (fun n : ℕ => -Real.log (β.columnMass μ n) / ((n+1 : ℕ) : ℝ))
      atTop (𝓝 (β.cost μ)) := by
  have hc := h.discreteCost_tendsto hμ
  have ht := (typeError_tendsto (Fintype.card (∀ i, X i))).comp (tendsto_add_atTop_nat 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hc.sub ht) (by simpa only [add_zero] using hc.add ht)
    ((h.column_bounds hμ).mono fun _ hn => hn.2.1) ((h.column_bounds hμ).mono fun _ hn => hn.2.2)

end EdgeTables
end
end ETCore
