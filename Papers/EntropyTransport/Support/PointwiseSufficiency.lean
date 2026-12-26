import Papers.EntropyTransport.Support.Comparison
import Papers.EntropyTransport.Support.Extension
import Papers.EntropyTransport.Support.RationalLaw

open scoped Classical
open ETBase

namespace ETCore
noncomputable section

variable {U V T : Type} [Fintype U] [Fintype V] [Fintype T]
variable {F : SimpleGraph U} {G : SimpleGraph V} {K : SimpleGraph T} {c : ℝ}

namespace Law

theorem entropy_le_log_card (p : Law T) : p.entropy ≤ Real.log (Fintype.card T) :=
  finiteEntropy_le_log_card p.nonneg p.mass

theorem entropy_le_log_image (p : Law T) (f : U → T)
    (h : ∀ x, 0 < p.val x → ∃ u, f u = x) :
    Nonempty U ∧ p.entropy ≤ Real.log (Fintype.card U) := by
  obtain ⟨x, hx⟩ := p.exists_pos
  obtain ⟨a, _⟩ := h x hx
  let g : T → U := fun y => if hy : 0 < p.val y then (h y hy).choose else a
  have he : (p.push g).push f = p := by
    rw [push_push]
    refine Eq.trans ?_ p.push_id
    apply Subtype.ext
    apply finitePushforward_eq_of_agree_on_support
    intro y hy
    have hp := (p.nonneg y).lt_of_ne (Ne.symm hy)
    simp only [Function.comp_apply, g, dif_pos hp, id_eq]
    exact (h y hp).choose_spec
  have hh : ((p.push g).push f).entropy ≤ (p.push g).entropy :=
    finiteEntropy_pushforward_le (p.push g).nonneg f
  rw [he] at hh
  exact ⟨⟨a⟩, hh.trans (p.push g).entropy_le_log_card⟩

def maxSingle [Nonempty V] {X : V → Type} [∀ i, Fintype (X i)] (p : Joint X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => (p.single i).entropy)

theorem single_le_max [Nonempty V] {X : V → Type} [∀ i, Fintype (X i)]
    (p : Joint X) (i : V) : (p.single i).entropy ≤ p.maxSingle :=
  Finset.le_sup' (fun j => (p.single j).entropy) (Finset.mem_univ i)

theorem maxSingle_le [Nonempty V] (p : Joint (fun _ : V => T)) :
    p.maxSingle ≤ Real.log (Fintype.card T) :=
  Finset.sup'_le _ _ fun i _ => (p.single i).entropy_le_log_card

end Law

def Pointwise [Nonempty V] (F : SimpleGraph U) (G : SimpleGraph V) (c : ℝ) : Prop :=
  (Fintype.card U : ℝ) ≤ c * Fintype.card V ∧
  ∀ (X : V → Type) [∀ i, Fintype (X i)] (p : Joint X), p.RationalAtoms →
    ∃ φ : F →g G, c * (p.entropy - Fintype.card V * p.maxSingle) ≤
      ((p.tables G).pull φ).maxEntropy - Fintype.card U * p.maxSingle

def homLaw (G : SimpleGraph V) (K : SimpleGraph T) [Nonempty (G →g K)] :
    Joint (fun _ : V => T) :=
  (Law.uniform (G →g K)).push (fun f => (f : V → T))

theorem homLaw_rational [Nonempty (G →g K)] : (homLaw G K).RationalAtoms :=
  Law.uniform_push_rational _

theorem homLaw_entropy [Nonempty (G →g K)] :
    (homLaw G K).entropy = Real.log (homCount G K) := by
  rw [homLaw, Law.entropy_push_injective _ DFunLike.coe_injective,
    Law.uniform_entropy, homCount_eq_card]

theorem homLaw_support [Nonempty (G →g K)] {x : V → T} (hx : 0 < (homLaw G K).val x)
    {i j : V} (e : G.Adj i j) : K.Adj (x i) (x j) := by
  obtain ⟨f, rfl, _⟩ := ((Law.uniform (G →g K)).push_apply_pos_iff
    (fun f => (f : V → T)) x).mp hx
  exact f.map_adj e

theorem extension_hom_support [Nonempty (G →g K)] (φ : F →g G)
    {p : Joint (fun _ : U => T)} (hp : p ∈ (((homLaw G K).tables G).pull φ).extensions)
    {x : U → T} (hx : 0 < p.val x) : ∃ f : F →g K, (f : U → T) = x := by
  refine ⟨⟨x, ?_⟩, rfl⟩
  intro u v huv
  have he := EdgeTables.pair_pos hp huv hx
  obtain ⟨y, hxy, hy⟩ := ((homLaw G K).push_apply_pos_iff
    (fun y => (y (φ u), y (φ v))) (x u, x v)).mp he
  obtain ⟨hu, hv⟩ := Prod.mk.inj hxy
  rw [← hu, ← hv]
  exact homLaw_support hy (φ.map_adj huv)

theorem extension_entropy_le_log_homCount [Nonempty (G →g K)] (φ : F →g G) :
    Nonempty (F →g K) ∧ (((homLaw G K).tables G).pull φ).maxEntropy ≤ Real.log (homCount F K) := by
  have h : ((homLaw G K).tables G).Compatible := ⟨homLaw G K, rfl⟩
  obtain ⟨p, hp, he, _⟩ := (h.pull φ).entropy_attained
  rw [← he, homCount_eq_card]
  exact p.entropy_le_log_image (fun f : F →g K => (f : U → T))
    (fun _ hx => extension_hom_support φ hp hx)

theorem Pointwise.compares [Nonempty V] (h : Pointwise F G c) (hc : 0 < c) :
    Compares F G c := by
  apply compares_of_finite hc.le
  intro T _ _ K
  by_cases h0 : Nonempty (G →g K)
  · letI := h0
    obtain ⟨φ, hφ⟩ := h.2 _ (homLaw G K) homLaw_rational
    obtain ⟨hf, hb⟩ := extension_entropy_le_log_homCount (K := K) φ
    rw [comparison_iff_log F G K c hf h0]
    rw [homLaw_entropy] at hφ
    have hh := mul_le_mul_of_nonneg_left (homLaw G K).maxSingle_le (sub_nonneg.mpr h.1)
    linarith only [hφ, hb, hh]
  · have he := (homDensity_eq_zero_iff G K).mpr (not_nonempty_iff.mp h0)
    rw [he, Real.zero_rpow hc.ne']
    exact homDensity_nonneg F K

end
end ETCore
