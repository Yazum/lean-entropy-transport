import Papers.EntropyTransport.Support.Orbits
import Papers.EntropyTransport.Support.PaddedHost
import Papers.EntropyTransport.Support.Factors

open scoped Classical

namespace ETCore.Padded
noncomputable section

variable {V T J : Type} {G : SimpleGraph V} {K : SimpleGraph T} {w : J → (G →g K)}

def permute (w : J → (G →g K)) (σ : Equiv.Perm J) : host w ≃g host w where
  toFun x := (x.1, x.2 ∘ σ)
  invFun x := (x.1, x.2 ∘ σ.symm)
  left_inv x := Prod.ext rfl (funext fun j => congrArg x.2 (σ.apply_symm_apply j))
  right_inv x := Prod.ext rfl (funext fun j => congrArg x.2 (σ.symm_apply_apply j))
  map_rel_iff' := by
    intro x y
    constructor
    · rintro ⟨e, τ, hτ⟩
      refine ⟨e, σ.symm.trans τ, fun t => ?_⟩
      have hh : x.2 (σ (σ.symm t)) = w (τ (σ.symm t)) x.1 ∧
          y.2 (σ (σ.symm t)) = w (τ (σ.symm t)) y.1 := hτ (σ.symm t)
      rw [σ.apply_symm_apply] at hh
      exact hh
    · rintro ⟨e, τ, hτ⟩
      exact ⟨e, σ.trans τ, fun t => hτ (σ t)⟩

def Invariant (w : J → (G →g K)) : Prop :=
  ∀ ρ : G ≃g G, ∃ σ : Equiv.Perm J, ∀ t i, w (σ t) i = w t (ρ i)

def rename (w : J → (G →g K)) (ρ : G ≃g G) (σ : Equiv.Perm J)
    (hσ : ∀ t i, w (σ t) i = w t (ρ i)) : host w ≃g host w where
  toFun x := (ρ x.1, x.2)
  invFun x := (ρ.symm x.1, x.2)
  left_inv x := Prod.ext (ρ.symm_apply_apply _) rfl
  right_inv x := Prod.ext (ρ.apply_symm_apply _) rfl
  map_rel_iff' := by
    intro x y
    constructor
    · rintro ⟨e, τ, hτ⟩
      refine ⟨ρ.map_adj_iff.mp e, τ.trans σ, fun t => ?_⟩
      simp only [Equiv.trans_apply, hσ]
      exact hτ t
    · rintro ⟨e, τ, hτ⟩
      refine ⟨ρ.map_adj_iff.mpr e, τ.trans σ.symm, fun t => ?_⟩
      change x.2 t = w (σ.symm (τ t)) (ρ x.1) ∧ y.2 t = w (σ.symm (τ t)) (ρ y.1)
      simp only [← hσ, Equiv.apply_symm_apply]
      exact hτ t

theorem Invariant.lift (h : Invariant w) (ρ : G ≃g G) :
    ∃ f : host w ≃g host w, ∀ i, f (sectionMap w i) = sectionMap w (ρ i) := by
  obtain ⟨σ, hσ⟩ := h ρ
  exact ⟨(rename w ρ σ hσ).trans (permute w σ), fun i =>
    Prod.ext rfl (funext fun t => hσ t i)⟩

theorem inactive_equivalent {a b : V × (J → T)} (ha : ¬active w a) (hb : ¬active w b) :
    (vertexRel (host w)).r a b := by
  have he {x y} (h : (host w).Adj x y) : Equiv.swap a b x = x :=
    Equiv.swap_apply_of_ne_of_ne (fun e => ha (e ▸ active_of_adj h))
      (fun e => hb (e ▸ active_of_adj h))
  have hm {x y} (h : (host w).Adj x y) : (host w).Adj (Equiv.swap a b x) (Equiv.swap a b y) := by
    rw [he h, he h.symm]
    exact h
  let ρ : host w ≃g host w :=
    { toEquiv := Equiv.swap a b
      map_rel_iff' := by
        intro x y
        exact ⟨fun h => by simpa only [Equiv.swap_apply_self] using hm h, hm⟩ }
  exact ⟨ρ, Equiv.swap_apply_left _ _⟩

theorem Invariant.vertex_bound [Fintype V] [Nonempty V] (h : Invariant w) :
    vertexOrbitCount (host w) ≤ vertexOrbitCount G + 1 := by
  have hl (ρ : G ≃g G) (i : V) :
      (vertexRel (host w)).r (sectionMap w i) (sectionMap w (ρ i)) := by
    obtain ⟨f, hf⟩ := h.lift ρ
    exact ⟨f, hf i⟩
  have hc (y) (hy : active w y) :
      ∃ i, (vertexRel (host w)).r (sectionMap w i) y := by
    obtain ⟨σ, hσ⟩ := hy
    exact ⟨y.1, permute w σ, Prod.ext rfl (funext fun t => (hσ t).symm)⟩
  by_cases he : ∃ r, ¬active w r
  · obtain ⟨r, hr⟩ := he
    apply vertex_orbits_le (sectionMap w) r hl
    intro y
    by_cases hy : active w y
    · exact Or.inr (hc y hy)
    · exact Or.inl (inactive_equivalent hr hy)
  · push Not at he
    exact vertex_orbits_le (sectionMap w) (sectionMap w (Classical.arbitrary V)) hl
      (fun y => Or.inr (hc y (he y)))

def sectionEdge (w : J → (G →g K)) (e : Edge G) : Edge (host w) :=
  (sectionMap w).toHom.mapEdgeSet e

theorem Invariant.edge_bound [Fintype V] (h : Invariant w) :
    edgeOrbitCount (host w) ≤ edgeOrbitCount G := by
  apply edge_orbits_le (sectionEdge w)
  · intro ρ e
    obtain ⟨f, hf⟩ := h.lift ρ
    refine ⟨f, Subtype.ext ?_⟩
    change Sym2.map f (Sym2.map (sectionMap w) e.val) =
      Sym2.map (sectionMap w) (Sym2.map ρ e.val)
    rw [Sym2.map_map, Sym2.map_map, show f ∘ sectionMap w = sectionMap w ∘ ρ from funext hf]
  · intro d
    change Edge (host w) at d
    obtain ⟨he, σ, hσ⟩ := d.adj
    let e : Edge G := ⟨s(d.src.1, d.dst.1), he⟩
    refine ⟨e, permute w σ, Subtype.ext ?_⟩
    have hx : permute w σ (sectionMap w d.src.1) = d.src :=
      Prod.ext rfl (funext fun t => (hσ t).1.symm)
    have hy : permute w σ (sectionMap w d.dst.1) = d.dst :=
      Prod.ext rfl (funext fun t => (hσ t).2.symm)
    change s(permute w σ (sectionMap w d.src.1), permute w σ (sectionMap w d.dst.1)) = d.val
    rw [hx, hy, d.rep]

def repeated (G : SimpleGraph V) (K : SimpleGraph T) (J : Type) :
    ((G →g K) × J) → G →g K := Prod.fst

theorem repeated_invariant (G : SimpleGraph V) (K : SimpleGraph T) (J : Type) :
    Invariant (repeated G K J) := by
  intro ρ
  let e : Equiv.Perm (G →g K) :=
    { toFun := fun f => f.comp ρ.toHom
      invFun := fun f => f.comp ρ.symm.toHom
      left_inv := fun f => DFunLike.ext _ _ fun i => congrArg f (ρ.apply_symm_apply i)
      right_inv := fun f => DFunLike.ext _ _ fun i => congrArg f (ρ.symm_apply_apply i) }
  exact ⟨e.prodCongr (Equiv.refl J), fun _ _ => rfl⟩

end
end ETCore.Padded
