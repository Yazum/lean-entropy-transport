import Papers.EntropyTransport.SwitchOptimum
import Papers.EntropyTransport.Support.ForestCost

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore
namespace Switch
variable {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}
    {X Y : V → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

theorem single_H (p : Joint X) (i : V) : (p.single i).entropy = p.H {i,i} := by
  rw [Law.H_pair]
  have hd : (p.single i).push (fun z => (z,z)) = p.pair i i := p.push_push _ _
  rw [← hd,Law.entropy_push_injective _ (fun _ _ h => (Prod.mk.inj h).1)]

def Determines (φ : F →g G) : Prop :=
  ∀ {X Y : V → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (p : Joint X) (q : Joint Y), (∀ S, p.H S = q.H S) → optimum φ p = optimum φ q

theorem forest_determines (φ : F →g G) (hF : ∀ i, ∃ j, F.Adj i j)
    (ha : F.IsAcyclic) : Determines φ := by
  intro X Y _ _ p q he
  have hx : p.pull φ ∈ ((p.tables G).pull φ).extensions := p.tables_pull φ
  have hy : q.pull φ ∈ ((q.tables G).pull φ).extensions := q.tables_pull φ
  rw [optimum,optimum,ETCore.Forest.maximum ha hF hx,ETCore.Forest.maximum ha hF hy]
  simp only [Law.info,Law.mutualInfo,Law.pull_single,Law.pull_pair,single_H,
    ← Law.H_pair,he]
end Switch

#print axioms Switch.forest_determines
end
end EntropyTransport
