import Papers.EntropyTransport.Support.Comparison

open scoped Classical
open ETBase

namespace ETCore
noncomputable section

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

def oneActive (G : SimpleGraph V) (n : ℕ) : SimpleGraph (V × Fin (n+1)) where
  Adj x y := G.Adj x.1 y.1 ∧ x.2 = 0 ∧ y.2 = 0
  symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

def oneActiveEquiv (hF : ∀ i, ∃ j, F.Adj i j) (G : SimpleGraph V) (n : ℕ) :
    (F →g oneActive G n) ≃ (F →g G) where
  toFun f := ⟨fun i => (f i).1, fun e => (f.map_adj e).1⟩
  invFun f := ⟨fun i => (f i, 0), fun e => ⟨f.map_adj e, rfl, rfl⟩⟩
  left_inv f := by
    apply DFunLike.ext
    intro i
    obtain ⟨j, hij⟩ := hF i
    exact Prod.ext rfl (f.map_adj hij).2.1.symm
  right_inv _ := rfl

theorem homCount_oneActive (hF : ∀ i, ∃ j, F.Adj i j) (G : SimpleGraph V) (n : ℕ) :
    homCount F (oneActive G n) = homCount F G :=
  Nat.card_congr (oneActiveEquiv hF G n)

variable [Fintype U] [Fintype V] [Nonempty V] {c : ℝ}

theorem Compares.vertex_bound (h : Compares F G c)
    (hF : ∀ i, ∃ j, F.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j) :
    (Fintype.card U : ℝ) ≤ c * Fintype.card V := by
  by_contra! hbad
  let a := (Fintype.card U : ℝ) - c * Fintype.card V
  let b := Real.log (homCount F G) - c * Real.log (homCount G G)
  have ha : 0 < a := sub_pos.mpr hbad
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (b / a))
  have hg : Nonempty (G →g oneActive G n) :=
    ⟨(oneActiveEquiv hG G n).symm SimpleGraph.Hom.id⟩
  have hi := (comparison_iff_log F G (oneActive G n) c (h.hom _ hg) hg).mp (h.finite _)
  rw [homCount_oneActive hG, homCount_oneActive hF, Fintype.card_prod, Fintype.card_fin] at hi
  have hp : (n : ℝ) ≤ ((Fintype.card V * (n+1) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  have hh := (Real.log_lt_log (Real.exp_pos _) (hn.trans_le hp))
  rw [Real.log_exp, div_lt_iff₀ ha] at hh
  unfold a b at hh
  linarith only [hi, hh]

end
end ETCore
