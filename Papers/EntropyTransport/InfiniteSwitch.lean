import Papers.EntropyTransport.FiniteAlphabetLimit
import Papers.EntropyTransport.MeasurePush
import Papers.EntropyTransport.Sixteen

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore MeasureTheory
namespace Switch
attribute [local instance 2000] dec

def coordinateLaw (i j : ℕ) (h : i+j = 2) (I : Finset ℕ) :
    Measure (I → Fin 16) := (joint I i j h).asFinite.toMeasure

instance coordProb (i j : ℕ) (h : i+j = 2) (I : Finset ℕ) :
    IsProbabilityMeasure (coordinateLaw i j h I) := by
  unfold coordinateLaw
  infer_instance

theorem map_injection {i j : ℕ} (h : i+j = 2) {U V : Type} [Fintype U] [Fintype V]
    {f : U → V} (hf : Function.Injective f) :
    (joint U i j h).asFinite.toMeasure =
      (joint V i j h).asFinite.toMeasure.map (fun x => x ∘ f) := by
  have he := measure_push (joint V i j h) (fun x => x ∘ f)
  change ((joint V i j h).pull f).asFinite.toMeasure = _ at he
  rw [joint_pull hf] at he
  exact he

theorem compatible {i j : ℕ} (h : i+j = 2) :
    IsProjectiveMeasureFamily (α := fun _ : ℕ => Fin 16) (coordinateLaw i j h) := by
  intro I J hJI
  let a := fun x : J => (⟨x.val,hJI x.property⟩ : I)
  have ha : Function.Injective a := fun _ _ he => Subtype.ext (congrArg (fun z : I => z.val) he)
  unfold coordinateLaw
  exact map_injection h ha

theorem infinite_joint {i j : ℕ} (h : i+j = 2) :
    ∃ μ : Measure (ℕ → Fin 16), IsProbabilityMeasure μ ∧
      ∀ (V : Type) [Fintype V] (f : V → ℕ), Function.Injective f →
        μ.map (fun x => x ∘ f) = (joint V i j h).asFinite.toMeasure := by
  obtain ⟨μ,hμ,hp⟩ := infinite_law (compatible h)
  refine ⟨μ,hμ,?_⟩
  intro V _ f hf
  let I := univ.image f
  let a := fun v => (⟨f v,mem_image.mpr ⟨v,mem_univ _,rfl⟩⟩ : I)
  have ha : Function.Injective a := fun _ _ he => hf (congrArg Subtype.val he)
  have he : (fun x : ℕ → Fin 16 => x ∘ f) =
      (fun y : I → Fin 16 => y ∘ a) ∘ I.restrict := rfl
  rw [he]
  have hm : Measurable (fun y : I → Fin 16 => y ∘ a) := measurable_of_countable _
  have hr : Measurable (I.restrict : (ℕ → Fin 16) → (I → Fin 16)) := measurable_restrict I
  rw [← Measure.map_map hm hr, hp I]
  exact (map_injection h ha).symm

end Switch

#print axioms Switch.compatible
#print axioms Switch.infinite_joint
end
end EntropyTransport
