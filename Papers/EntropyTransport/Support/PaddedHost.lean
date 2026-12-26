import Papers.EntropyTransport.Support.TypeBounds
import Papers.EntropyTransport.Support.FiniteGraphProfiles

open scoped Classical
open ETBase

namespace ETCore.Padded
noncomputable section

variable {V T U J : Type} {G : SimpleGraph V} {K : SimpleGraph T} {F : SimpleGraph U}

def active (w : J → (G →g K)) (x : V × (J → T)) : Prop :=
  ∃ σ : Equiv.Perm J, ∀ t, x.2 t = w (σ t) x.1

def host (w : J → (G →g K)) : SimpleGraph (V × (J → T)) where
  Adj x y := G.Adj x.1 y.1 ∧
    ∃ σ : Equiv.Perm J, ∀ t, x.2 t = w (σ t) x.1 ∧ y.2 t = w (σ t) y.1
  symm x y h := by
    obtain ⟨hxy, σ, hσ⟩ := h
    exact ⟨hxy.symm, σ, fun t => (hσ t).symm⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

theorem joint_test [Fintype J] (w : J → (G →g K)) (x y : V × (J → T)) :
    (host w).Adj x y ↔ G.Adj x.1 y.1 ∧
      code (fun t => (x.2 t, y.2 t)) = code (fun t => (w t x.1, w t y.1)) := by
  rw [code_eq_iff_perm]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, funext fun t => Prod.ext (hσ t).1.symm (hσ t).2.symm⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, fun t => Prod.mk.inj (congrFun hσ t).symm⟩

theorem active_of_adj {w : J → (G →g K)} {x y} (e : (host w).Adj x y) :
    active w x := by
  obtain ⟨_, σ, hσ⟩ := e
  exact ⟨σ, fun t => (hσ t).1⟩

def project (w : J → (G →g K)) : host w →g G := ⟨Prod.fst, fun h => h.1⟩

def column (w : J → (G →g K)) (t : J) : host w →g K where
  toFun x := x.2 t
  map_rel' := by
    intro x y h
    obtain ⟨hxy, σ, hσ⟩ := h
    rw [(hσ t).1, (hσ t).2]
    exact (w (σ t)).map_adj hxy

def sectionMap (w : J → (G →g K)) : G ↪g host w where
  toFun i := (i, fun t => w t i)
  inj' := fun _ _ he => congrArg Prod.fst he
  map_rel_iff' := ⟨fun h => h.1, fun h => ⟨h, Equiv.refl _, fun _ => ⟨rfl, rfl⟩⟩⟩

theorem retract (w : J → (G →g K)) (i : V) : project w (sectionMap w i) = i := rfl

def sections (w : J → (G →g K)) (v : WordTypeClass w) : G →g host w where
  toFun i := (i, fun t => v.val t i)
  map_rel' := by
    intro i j h
    obtain ⟨σ, hσ⟩ := (mem_wordTypeClass_iff _ _).mp v.property
    exact ⟨h, σ, fun t =>
      ⟨congrArg (fun f : G →g K => f i) (congrFun hσ t).symm,
       congrArg (fun f : G →g K => f j) (congrFun hσ t).symm⟩⟩

theorem sections_injective (w : J → (G →g K)) : Function.Injective (sections w) := by
  intro a b h
  apply Subtype.ext
  funext t
  apply DFunLike.ext
  intro i
  exact congrFun (congrArg Prod.snd (DFunLike.congr_fun h i)) t

def encode (w : J → (G →g K)) (f : F →g host w) : (F →g G) × (J → F →g K) :=
  ((project w).comp f, fun t => (column w t).comp f)

theorem encode_injective (w : J → (G →g K)) : Function.Injective (encode (F := F) w) := by
  intro a b h
  apply DFunLike.ext
  intro i
  refine Prod.ext (DFunLike.congr_fun (congrArg Prod.fst h) i) ?_
  funext t
  exact DFunLike.congr_fun (congrFun (congrArg Prod.snd h) t) i

variable [Fintype V] [Fintype T] [Fintype U] [Fintype J]

theorem lower (w : J → (G →g K)) :
    Fintype.card (WordTypeClass w) ≤ homCount G (host w) := by
  rw [homCount_eq_card]
  exact Fintype.card_le_of_injective _ (sections_injective w)

theorem upper (w : J → (G →g K)) (F : SimpleGraph U) :
    homCount F (host w) ≤ homCount F G * homCount F K ^ Fintype.card J := by
  rw [homCount_eq_card, homCount_eq_card, homCount_eq_card, ← Fintype.card_fun,
    ← Fintype.card_prod]
  exact Fintype.card_le_of_injective _ (encode_injective w)

theorem density_upper (w : J → (G →g K)) (F : SimpleGraph U) :
    homDensity F (host w) ≤ homDensity F K ^ Fintype.card J := by
  have hh : homDensity F (host w) ≤ homDensity F G * homDensity F K ^ Fintype.card J := by
    simp only [homDensity, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
      Nat.cast_mul, Nat.cast_pow, mul_pow, div_pow, div_mul_div_comm]
    rw [pow_right_comm (Fintype.card T : ℝ)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast upper w F
  exact hh.trans (mul_le_of_le_one_left (pow_nonneg (homDensity_nonneg _ _) _)
    (homDensity_le_one _ _))

end
end ETCore.Padded
