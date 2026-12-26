import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Positivity

open scoped Classical BigOperators

namespace ETBase

variable {V V' W W' U : Type*}

noncomputable def homCount (F : SimpleGraph V) (G : SimpleGraph W) : ℕ :=
  Nat.card (F →g G)

noncomputable def homDensity (F : SimpleGraph V) (G : SimpleGraph W) : ℝ :=
  (homCount F G : ℝ) / (Nat.card W : ℝ) ^ Nat.card V

def homEquivAssignments (F : SimpleGraph V) (G : SimpleGraph W) :
    (F →g G) ≃ {f : V → W // ∀ u v, F.Adj u v → G.Adj (f u) (f v)} where
  toFun f := ⟨f, fun _ _ h => f.map_adj h⟩
  invFun f := ⟨f.1, fun h => f.2 _ _ h⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Finite

variable [Fintype V] [Fintype W]

theorem homCount_eq_card (F : SimpleGraph V) (G : SimpleGraph W) :
    homCount F G = Fintype.card (F →g G) :=
  Nat.card_eq_fintype_card

theorem homCount_pos_iff (F : SimpleGraph V) (G : SimpleGraph W) :
    0 < homCount F G ↔ Nonempty (F →g G) := by
  rw [homCount_eq_card]
  exact Fintype.card_pos_iff

theorem homCount_eq_card_filter (F : SimpleGraph V) (G : SimpleGraph W) :
    homCount F G =
      (Finset.univ.filter (fun f : V → W => ∀ u v, F.Adj u v → G.Adj (f u) (f v))).card := by
  rw [homCount, Nat.card_congr (homEquivAssignments F G), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

theorem homCount_eq_sum (F : SimpleGraph V) (G : SimpleGraph W) :
    (homCount F G : ℝ) =
      ∑ f : V → W, if (∀ u v, F.Adj u v → G.Adj (f u) (f v)) then 1 else 0 := by
  rw [homCount_eq_card_filter, Finset.sum_boole]

theorem homCount_le_card_pow (F : SimpleGraph V) (G : SimpleGraph W) :
    homCount F G ≤ Nat.card W ^ Nat.card V := by
  calc
    _ ≤ Nat.card (V → W) := Nat.card_le_card_of_injective
      (fun f : F →g G => (f : V → W)) DFunLike.coe_injective
    _ = _ := Nat.card_fun

omit [Fintype V] [Fintype W] in
theorem homDensity_nonneg (F : SimpleGraph V) (G : SimpleGraph W) :
    0 ≤ homDensity F G := by
  unfold homDensity
  positivity

theorem homDensity_le_one (F : SimpleGraph V) (G : SimpleGraph W) :
    homDensity F G ≤ 1 := by
  have hbound : (homCount F G : ℝ) ≤ (Nat.card W : ℝ) ^ Nat.card V := by
    exact_mod_cast homCount_le_card_pow F G
  exact div_le_one_of_le₀ hbound (by positivity)

theorem homDensity_pos_iff [Nonempty W] (F : SimpleGraph V) (G : SimpleGraph W) :
    0 < homDensity F G ↔ Nonempty (F →g G) := by
  have hden : 0 < (Nat.card W : ℝ) ^ Nat.card V :=
    pow_pos (Nat.cast_pos.mpr Nat.card_pos) _
  rw [homDensity, div_pos_iff_of_pos_right hden, Nat.cast_pos, homCount_pos_iff]

theorem homDensity_eq_zero_iff [Nonempty W] (F : SimpleGraph V) (G : SimpleGraph W) :
    homDensity F G = 0 ↔ IsEmpty (F →g G) := by
  rw [← not_nonempty_iff, ← homDensity_pos_iff]
  exact ⟨fun h => by rw [h]; exact lt_irrefl 0,
    fun h => le_antisymm (not_lt.mp h) (homDensity_nonneg F G)⟩

end Finite

def homSourceIsoEquiv (F : SimpleGraph V) (F' : SimpleGraph V') (G : SimpleGraph W)
    (e : F ≃g F') : (F →g G) ≃ (F' →g G) where
  toFun f := f.comp e.symm.toHom
  invFun f := f.comp e.toHom
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp

theorem homCount_source_iso (F : SimpleGraph V) (F' : SimpleGraph V') (G : SimpleGraph W)
    (e : F ≃g F') : homCount F G = homCount F' G :=
  Nat.card_congr (homSourceIsoEquiv F F' G e)

theorem homDensity_source_iso (F : SimpleGraph V) (F' : SimpleGraph V') (G : SimpleGraph W)
    (e : F ≃g F') : homDensity F G = homDensity F' G := by
  simp only [homDensity, homCount_source_iso F F' G e, Nat.card_congr e.toEquiv]

end ETBase
