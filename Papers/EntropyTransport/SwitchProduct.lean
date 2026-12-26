import Papers.EntropyTransport.Support.ScopeProducts

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore
namespace Switch

variable {U V : Type} [Fintype U] [Fintype V]
    {X Y : V → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

theorem pair_bundle (p : Joint X) (q : Joint Y) (i j : V) :
    (p.bundle q).pair i j =
      ((p.pair i j).tensor (q.pair i j)).push
        (fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2))) := by
  unfold ETCore.Law.pair ETCore.Law.bundle
  rw [Law.push_push, ← Law.tensor_push, Law.push_push]
  rfl

theorem pair_map (p : Joint X) (f : ∀ i, X i → Y i) (i j : V) :
    (p.relabel f).pair i j = (p.pair i j).push (Prod.map (f i) (f j)) :=
  (p.push_push _ _).trans (p.push_push (fun x => (x i, x j)) (Prod.map (f i) (f j))).symm

theorem pull_bundle (p : Joint X) (q : Joint Y) (φ : U → V) :
    (p.bundle q).pull φ = (p.pull φ).bundle (q.pull φ) := by
  unfold ETCore.Law.pull ETCore.Law.bundle
  rw [Law.push_push, ← Law.tensor_push, Law.push_push]
  rfl

/-- The graph extension optimum is additive for independent alphabets. -/
theorem maximum_bundle (G : SimpleGraph V) (p : Joint X) (q : Joint Y) :
    ((p.bundle q).tables G).maxEntropy =
      (p.tables G).maxEntropy + (q.tables G).maxEntropy := by
  have hp : (p.tables G).Compatible := ⟨p, rfl⟩
  have hq : (q.tables G).Compatible := ⟨q, rfl⟩
  have hr : ((p.bundle q).tables G).Compatible := ⟨_, rfl⟩
  apply le_antisymm
  · obtain ⟨r, h, he, _⟩ := hr.entropy_attained
    rw [← he]
    apply le_trans r.entropy_le_split
    apply add_le_add <;> apply EdgeTables.entropy_le <;> rw [EdgeTables.mem_extensions]
    · intro i j a
      rw [pair_map, EdgeTables.mem_extensions.mp h i j a]
      have hx : (p.bundle q).relabel (Y := X) (fun _ => Prod.fst) = p :=
        ((p.tensor q).push_push _ _).trans (p.tensor_fst q)
      exact (pair_map (p.bundle q) (Y := X) (fun _ => Prod.fst) i j).symm.trans
        (congrArg (fun x : Joint X => x.pair i j) hx)
    · intro i j a
      rw [pair_map, EdgeTables.mem_extensions.mp h i j a]
      have hx : (p.bundle q).relabel (Y := Y) (fun _ => Prod.snd) = q :=
        ((p.tensor q).push_push _ _).trans (p.tensor_snd q)
      exact (pair_map (p.bundle q) (Y := Y) (fun _ => Prod.snd) i j).symm.trans
        (congrArg (fun x : Joint Y => x.pair i j) hx)
  · obtain ⟨a, ha, ea, _⟩ := hp.entropy_attained
    obtain ⟨b, hb, eb, _⟩ := hq.entropy_attained
    rw [← ea, ← eb, ← Law.bundle_entropy]
    apply EdgeTables.entropy_le
    rw [EdgeTables.mem_extensions]
    intro i j h
    change _ = (p.bundle q).pair i j
    rw [pair_bundle, pair_bundle, EdgeTables.mem_extensions.mp ha i j h,
      EdgeTables.mem_extensions.mp hb i j h]
    rfl

end Switch

#print axioms Switch.maximum_bundle
#print axioms Switch.pull_bundle
end
end EntropyTransport
