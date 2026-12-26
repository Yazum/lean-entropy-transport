import Papers.EntropyTransport.Support.PieceFactors

open scoped Classical Topology
open Filter ETBase ETKernel

namespace ETCore.Pieces
noncomputable section

variable {U V T : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}
variable {X : V → Type} [∀ i, Fintype (X i)] {w : Law (F →g G)} {c : ℝ}
variable (P : Pieces G X)

theorem finite_replace [Fintype T] [Nonempty T] (hw : Certificate w c) (hc : 0 < c)
    (hF : ∀ i, ∃ j, F.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j)
    {K : SymmetricKernel T} (h0 : ∀ a b, 0 ≤ K a b) (h1 : ∀ a b, K a b ≤ 1) :
    P.expansion.finite K ^ c ≤ weighted w (fun φ => (P.pull φ).expansion.finite K) ∧
    P.expansion.finite K ^ c * correction w c (fun i => (Network.ofGraph (P.piece i)).finite K) ≤
      weighted w (fun φ => (P.pull φ).expansion.finite K) := by
  obtain ⟨ha, hb⟩ := P.factors_bounds h0 h1
  simp_rw [P.pull_expansion K, P.finite_expansion K]
  exact ⟨hw.uncorrected hc hF hG ha hb (siteLaw X T),
    ((partitionTransport_iff_certificate hF hG).mpr hw).corrected hc ha hb (siteLaw X T)⟩

theorem replace (hw : Certificate w c) (hc : 0 < c)
    (hF : ∀ i, ∃ j, F.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j) (W : Graphon) :
    P.expansion.density W ^ c ≤
      (∏ φ : w.Atoms, (P.pull φ.val).expansion.density W ^ w.val φ.val) ∧
    ((∀ i, 0 < W.homDensity (P.piece i)) →
      P.expansion.density W ^ c * (∏ i, W.homDensity (P.piece i) ^ (vertexLoad w i - c)) ≤
        ∏ φ : w.Atoms, (P.pull φ.val).expansion.density W ^ w.val φ.val) := by
  let N : Option w.Atoms ⊕ V → Network
    | .inl none => P.expansion
    | .inl (some φ) => (P.pull φ.val).expansion
    | .inr i => Network.ofGraph (P.piece i)
  obtain ⟨K, h0, h1, ht⟩ := Network.approximate N W
  have hL : Tendsto (fun n => P.expansion.finite (K n) ^ c) atTop
      (𝓝 (P.expansion.density W ^ c)) :=
    (ht (.inl none)).rpow_const (Or.inr hc.le)
  have hR : Tendsto (fun n => weighted w (fun φ => (P.pull φ).expansion.finite (K n)))
      atTop (𝓝 (∏ φ : w.Atoms, (P.pull φ.val).expansion.density W ^ w.val φ.val)) := by
    unfold weighted
    exact tendsto_finsetProd _ fun φ _ =>
      (ht (.inl (some φ))).rpow_const (Or.inr φ.property.le)
  have hi (n : ℕ) := P.finite_replace hw hc hF hG (K := K n) (h0 n) (h1 n)
  refine ⟨le_of_tendsto_of_tendsto' hL hR fun n => (hi n).1, ?_⟩
  intro hp
  have hm (i : V) : Tendsto (fun n => (Network.ofGraph (P.piece i)).finite (K n))
      atTop (𝓝 (W.homDensity (P.piece i))) := by
    rw [← Network.ofGraph_density]
    exact ht (.inr i)
  have hs := tendsto_finsetProd Finset.univ fun i _ =>
    (hm i).rpow_const (p := vertexLoad w i - c) (Or.inl (hp i).ne')
  exact le_of_tendsto_of_tendsto' (hL.mul hs) hR fun n => (hi n).2

theorem replace_simple (hw : Certificate w c) (hc : 0 < c)
    (hF : ∀ i, ∃ j, F.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j)
    (hg : Function.Injective P.expansion.ends)
    (hf : ∀ φ : w.Atoms, Function.Injective (P.pull φ.val).expansion.ends)
    (W : Graphon) :
    W.homDensity P.expansion.graph ^ c ≤
      (∏ φ : w.Atoms, W.homDensity (P.pull φ.val).expansion.graph ^ w.val φ.val) ∧
    ((∀ i, 0 < W.homDensity (P.piece i)) →
      W.homDensity P.expansion.graph ^ c *
        (∏ i, W.homDensity (P.piece i) ^ (vertexLoad w i - c)) ≤
        ∏ φ : w.Atoms, W.homDensity (P.pull φ.val).expansion.graph ^ w.val φ.val) := by
  have hs (φ : w.Atoms) := (P.pull φ.val).expansion.density_simple (hf φ) W
  simpa only [P.expansion.density_simple hg W, hs] using P.replace hw hc hF hG W

end
end ETCore.Pieces
