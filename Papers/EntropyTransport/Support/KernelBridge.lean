import Papers.EntropyTransport.Support.KernelPullback
import Mathlib.Probability.Kernel.Representation
import Papers.EntropyTransport.Support.Comparison
import Papers.EntropyTransport.Support.Factors

open ETBase ETKernel MeasureTheory
open scoped Classical

namespace ETCore
noncomputable section

variable {T U V : Type} [Fintype T] [Fintype U] [Fintype V]

def Law.asFinite (μ : Law T) : FiniteProbability T := ⟨μ.val, μ.nonneg, μ.mass⟩

theorem Law.represents_kernel (μ : Law T) (K : SymmetricKernel T)
    (h0 : ∀ x y, 0 ≤ K x y) (h1 : ∀ x y, K x y ≤ 1) :
    ∃ W : Graphon, ∀ {J : Type} [Fintype J] (H : SimpleGraph J),
      W.homDensity H = finiteDensity H μ.asFinite K := by
  letI : MeasurableSpace T := ⊤
  obtain ⟨x, _⟩ := μ.exists_pos
  letI : Nonempty T := ⟨x⟩
  obtain ⟨f, hf, he⟩ := Measure.exists_measurable_map_eq μ.asFinite.toMeasure
  let W := Graphon.ofMeasurable (fun x y => K (f x) (f y))
    ((measurable_of_countable (fun z : T × T => K z.1 z.2)).comp (hf.prodMap hf))
    (fun x y => K.symm _ _) (fun x y => h0 _ _) (fun x y => h1 _ _)
  refine ⟨W, ?_⟩
  intro J _ H
  exact kernelDensity_pullback_finite H volume μ.asFinite (f := f) ⟨hf, he⟩ K

theorem Compares.weighted {F : SimpleGraph U} {G : SimpleGraph V} {c : ℝ}
    (h : Compares F G c) (μ : Law T) (K : SymmetricKernel T)
    (h0 : ∀ x y, 0 ≤ K x y) (h1 : ∀ x y, K x y ≤ 1) :
    finiteDensity G μ.asFinite K ^ c ≤ finiteDensity F μ.asFinite K := by
  obtain ⟨W, hW⟩ := μ.represents_kernel K h0 h1
  simpa only [hW] using h W

end
end ETCore
