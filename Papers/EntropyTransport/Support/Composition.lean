import Papers.EntropyTransport.Support.Transport

open scoped Classical
open ETBase

namespace ETCore
noncomputable section

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
variable {F : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W} {c d : ℝ}

namespace Law

def point (i : U) : Law U :=
  ⟨fun j => if i = j then 1 else 0, fun j => by by_cases h : i = j <;> simp [h], by simp⟩

theorem expect_point (i : U) (f : U → ℝ) : (point i).expect f = f i := by
  simp [point, expect, finiteExpectation]

theorem expect_tensor (u : Law V) (w : Law U) (f : V × U → ℝ) :
    (u.tensor w).expect f = u.expect (fun j => w.expect (fun i => f (j,i))) := by
  simp only [expect, finiteExpectation, tensor, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

omit [Fintype W] in
theorem load_comp {w : Law I} {u : Law J} (k : J × I → K)
    (f : I → U → V) (g : J → V → W) (l : K → U → W)
    (hk : ∀ j i a, l (k (j,i)) a = g j (f i a))
    (hf : ∀ v, w.load f v ≤ c) (hg : ∀ b, u.load g b ≤ d)
    (hc : 0 ≤ c) (b : W) : ((u.tensor w).push k).load l b ≤ c * d := by
  have hb := mul_le_mul_of_nonneg_left (hg b) hc
  unfold load at hb ⊢
  rw [expect_push, expect_tensor]
  rw [← expect_const_mul] at hb
  refine le_trans (u.expect_mono fun j => ?_) hb
  simp only [Function.comp_apply, hk]
  rw [← w.load_sum f (fun v => if g j v = b then 1 else 0), Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hf v) (by split <;> simp)

end Law

def compose (w : Law (F →g G)) (u : Law (G →g H)) : Law (F →g H) :=
  (u.tensor w).push fun z => z.1.comp z.2

theorem Certificate.compose {w : Law (F →g G)} {u : Law (G →g H)}
    (hw : Certificate w c) (hu : Certificate u d) (hc : 0 ≤ c) :
    Certificate (ETCore.compose w u) (c*d) := by
  constructor
  · exact Law.load_comp (w := w) (u := u) (fun z => z.1.comp z.2)
      (fun φ i => φ i) (fun ψ j => ψ j) (fun χ i => χ i)
      (fun _ _ _ => rfl) hw.vertex hu.vertex hc
  · exact Law.load_comp (w := w) (u := u) (fun z => z.1.comp z.2)
      Edge.image Edge.image Edge.image
      (fun ψ φ e => Subtype.ext (Sym2.map_map (f := φ) (g := ψ) e.val).symm)
      hw.edge hu.edge hc
  · intro X _ μ hμ β hβ
    rw [ETCore.compose, Law.expect_push, Law.expect_tensor, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu.information X μ hμ β hβ) hc)
    rw [← Law.expect_const_mul]
    apply u.expect_mono
    intro ψ
    simp only [Function.comp_apply]
    have hh := hw.information (fun v => X (ψ v)) (fun v => μ (ψ v))
      (fun v => hμ (ψ v)) (β.pull ψ) (hβ.pull ψ)
    simp_rw [EdgeTables.pull_comp] at hh
    exact hh

theorem Certificate.identity (G : SimpleGraph V) :
    Certificate (Law.point (SimpleGraph.Hom.id : G →g G)) 1 := by
  constructor
  · intro v
    rw [vertexLoad, Law.load, Law.expect_point]
    change (∑ i, if i = v then (1 : ℝ) else 0) ≤ 1
    simp
  · intro b
    have hi (e : Edge G) : Edge.image (SimpleGraph.Hom.id : G →g G) e = e :=
      Subtype.ext (congrFun Sym2.map_id e.val)
    simp only [edgeLoad, Law.load, Law.expect_point, hi]
    simp
  · intro X _ μ _ β _
    rw [Law.expect_point, one_mul]
    exact le_rfl

end
end ETCore
