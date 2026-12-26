import Papers.EntropyTransport.Support.Scopes
import Papers.EntropyTransport.Support.Tensor
import Papers.EntropyTransport.Support.RationalLaw

open scoped Classical
open ETBase
namespace ETCore
noncomputable section

namespace Law

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

theorem tensor_push (p : Law A) (q : Law B) (f : A → C) (g : B → D) :
    (p.tensor q).push (Prod.map f g) = (p.push f).tensor (q.push g) :=
  Subtype.ext (finitePushforward_prod_map _ _ _ _)

theorem tensor_entropy (p : Law A) (q : Law B) :
    (p.tensor q).entropy = p.entropy + q.entropy := finiteEntropy_prod _ _ p.mass q.mass

@[simp] theorem tensor_fst (p : Law A) (q : Law B) : (p.tensor q).push Prod.fst = p := by
  apply Subtype.ext
  funext a
  change finitePushforward (fun z : A × B => p.val z.1 * q.val z.2) Prod.fst a = _
  simp only [finitePushforward, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp [← Finset.mul_sum]
  · intro b _ hb
    simp [hb]
  · simp

@[simp] theorem tensor_snd (p : Law A) (q : Law B) : (p.tensor q).push Prod.snd = q := by
  apply Subtype.ext
  funext b
  change finitePushforward (fun z : A × B => p.val z.1 * q.val z.2) Prod.snd b = _
  simp only [finitePushforward, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single b]
  · simp [← Finset.sum_mul]
  · intro a _ ha
    simp [ha]
  · simp

theorem uniform_equiv [Nonempty A] [Nonempty B] (e : A ≃ B) :
    (uniform A).push e = uniform B :=
  (Subtype.ext (finitePushforward_uniform_comp_equiv e id) :
    (uniform A).push e = (uniform B).push id).trans (push_id _)

theorem tensor_uniform [Nonempty A] [Nonempty B] :
    (uniform A).tensor (uniform B) = uniform (A × B) :=
  Subtype.ext (funext fun z => (uniformFiniteWeight_prod z.1 z.2).symm)

end Law

variable {V : Type} [Fintype V] {X Y : V → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    {s : Finset (Finset V)}

namespace Law

def relabel (p : Joint X) (f : ∀ i, X i → Y i) : Joint Y :=
  p.push fun x i => f i (x i)

theorem relabel_single (p : Joint X) (f : ∀ i, X i → Y i) (i : V) :
    (p.relabel f).single i = (p.single i).push (f i) :=
  (p.push_push _ _).trans (p.push_push (fun x => x i) (f i)).symm

theorem relabel_entropy (p : Joint X) (e : ∀ i, X i ≃ Y i) :
    (p.relabel (fun i => e i)).entropy = p.entropy :=
  p.entropy_push_injective fun _ _ h => funext fun i => (e i).injective (congrFun h i)

def bundle (p : Joint X) (q : Joint Y) : Joint (fun i => X i × Y i) :=
  (p.tensor q).push (productAssignments X Y).symm

theorem bundle_entropy (p : Joint X) (q : Joint Y) :
    (p.bundle q).entropy = p.entropy + q.entropy :=
  ((p.tensor q).entropy_push_injective (productAssignments X Y).symm.injective).trans
    (tensor_entropy _ _)

theorem bundle_single (p : Joint X) (q : Joint Y) (i : V) :
    (p.bundle q).single i = (p.single i).tensor (q.single i) :=
  ((p.tensor q).push_push _ _).trans (tensor_push p q (fun x => x i) (fun y => y i))

theorem entropy_le_split (r : Joint (fun i => X i × Y i)) :
    r.entropy ≤ (r.relabel (Y := X) (fun _ => Prod.fst)).entropy +
      (r.relabel (Y := Y) (fun _ => Prod.snd)).entropy := by
  rw [← r.entropy_push_injective (productAssignments X Y).injective]
  exact finiteEntropy_pair_le_sum r.nonneg r.mass (fun z i => (z i).1) (fun z i => (z i).2)

end Law

namespace Scopes

end Scopes
end
end ETCore
