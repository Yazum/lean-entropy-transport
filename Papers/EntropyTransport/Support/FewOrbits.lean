import Papers.EntropyTransport.Support.PaddedDensity
import Papers.EntropyTransport.Support.PaddedOrbits

open scoped Classical Topology
open Filter ETBase

namespace ETCore.Padded
noncomputable section

variable {V T : Type} [Fintype V] [Fintype T] (G : SimpleGraph V) (K : SimpleGraph T)

abbrev Positions (n : ℕ) := (G →g K) × Fin (n+1)

abbrev Vertices (n : ℕ) := V × (Positions G K n → T)

def witness (n : ℕ) : SimpleGraph (Vertices G K n) :=
  host (repeated G K (Fin (n+1)))

def length (n : ℕ) := Fintype.card (Positions G K n)

theorem length_eq (n : ℕ) : length G K n = homCount G K * (n+1) := by
  rw [length, Fintype.card_prod, Fintype.card_fin, homCount_eq_card]

theorem order_eq (n : ℕ) : Fintype.card (Vertices G K n) =
    Fintype.card V * Fintype.card T ^ length G K n := by
  rw [Fintype.card_prod, Fintype.card_fun]
  rfl

theorem repeated_empirical [Nonempty (G →g K)] (n : ℕ) :
    empirical (repeated G K (Fin (n+1))) = Law.uniform (G →g K) := by
  apply Subtype.ext
  funext f
  let e : {z : Positions G K n // z.1 = f} ≃ Fin (n+1) :=
    { toFun := fun z => z.val.2
      invFun := fun i => ⟨(f, i), rfl⟩
      left_inv := by rintro ⟨⟨g, i⟩, hg⟩; cases hg; rfl
      right_inv := fun _ => rfl }
  have h : wordCount (repeated G K (Fin (n+1))) f = n+1 := by
    unfold wordCount
    simp only [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr e).trans (Nat.card_fin _)
  simp only [empirical, empiricalWeight, h, Law.uniform, uniformFiniteWeight,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have ha : 0 < (Fintype.card (G →g K) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  field_simp

theorem length_tendsto (hk : 0 < homCount G K) : Tendsto (length G K) atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ => n+1) ?_ (tendsto_add_atTop_nat 1)
  intro n
  rw [length_eq]
  exact Nat.le_mul_of_pos_left _ hk

theorem few_orbits [Nonempty V] [Nonempty T] (hk : 0 < homCount G K) :
    Tendsto (length G K) atTop atTop ∧
    (∀ n, (∃ i : G ↪g witness G K n, ∃ r : witness G K n →g G, ∀ v, r (i v) = v) ∧
      vertexOrbitCount (witness G K n) ≤ vertexOrbitCount G + 1 ∧
      edgeOrbitCount (witness G K n) ≤ edgeOrbitCount G) ∧
    Tendsto (fun n => homDensity G (witness G K n) ^ (length G K n : ℝ)⁻¹)
      atTop (𝓝 (homDensity G K)) ∧
    ∀ (U : Type) [Fintype U] (F : SimpleGraph U),
      limsup (fun n => homDensity F (witness G K n) ^ (length G K n : ℝ)⁻¹)
        atTop ≤ homDensity F K := by
  letI := (homCount_pos_iff G K).mp hk
  refine ⟨length_tendsto G K hk, ?_, ?_, ?_⟩
  · intro n
    let w := repeated G K (Fin (n+1))
    have h := repeated_invariant G K (Fin (n+1))
    exact ⟨⟨sectionMap w, project w, retract w⟩, h.vertex_bound, h.edge_bound⟩
  · exact uniform_limit (A := Positions G K) (fun n => repeated G K (Fin (n+1)))
      (repeated_empirical G K) (length_tendsto G K hk)
  · intro U _ F
    apply limsup_le_of_le
    · exact isCoboundedUnder_le_of_le atTop (x := 0) fun _ =>
        Real.rpow_nonneg (homDensity_nonneg _ _) _
    · exact Eventually.of_forall fun n => root_upper (repeated G K (Fin (n+1))) F

end
end ETCore.Padded
