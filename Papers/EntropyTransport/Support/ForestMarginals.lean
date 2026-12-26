import Papers.EntropyTransport.Support.ForestOrder
import Papers.EntropyTransport.Support.BinaryLaws
import Papers.EntropyTransport.Support.BagGluing

open scoped Classical
open ETBase
namespace ETCore
noncomputable section

variable {V : Type} [Fintype V] {X : V → Type} [∀ i, Fintype (X i)]
    {G : SimpleGraph V} {i j : V} {A : Finset V} {p q : Joint X}

namespace Law

theorem push_of_refinement {D E F : Type} [Fintype D] [Fintype E] [Fintype F]
    {p q : Law D} {f : D → E} {g : D → F} (h : p.push f = q.push f)
    (he : ∀ x y, f x = f y → g x = g y) : p.push g = q.push g := by
  letI : Nonempty D := ⟨p.exists_pos.choose⟩
  have hg : g ∘ Function.invFun f ∘ f = g :=
    funext fun x => he _ _ (Function.invFun_eq ⟨x, rfl⟩)
  have hf : (g ∘ Function.invFun f) ∘ f = g := hg
  exact (congrArg p.push hf.symm).trans ((p.push_push f _).symm.trans
    ((congrArg (fun r => Law.push r (g ∘ Function.invFun f)) h).trans
      ((q.push_push _ _).trans (congrArg q.push hf))))

theorem single_of_marginal (h : p.marginal A = q.marginal A) (hi : i ∈ A) :
    p.single i = q.single i :=
  push_of_refinement (f := restrictObservation id A) (g := fun x => x i) h
    (fun _ _ he => congrFun he ⟨i,hi⟩)

theorem pair_of_marginal (h : p.marginal A = q.marginal A) (hi : i ∈ A) (hj : j ∈ A) :
    p.pair i j = q.pair i j :=
  push_of_refinement (f := restrictObservation id A) (g := fun x => (x i,x j)) h
    (fun _ _ he => Prod.ext (congrFun he ⟨i,hi⟩) (congrFun he ⟨j,hj⟩))

theorem marginal_of_single (h : p.single i = q.single i) :
    p.marginal {i} = q.marginal {i} := by
  refine push_of_refinement (p := p) (q := q) (f := fun x => x i) (g := restrictObservation id {i})
    h (fun x y he => ?_)
  funext z
  obtain ⟨z,hz⟩ := z
  obtain rfl := Finset.mem_singleton.mp hz
  exact he

theorem marginal_empty (p q : Joint X) : p.marginal ∅ = q.marginal ∅ := by
  apply Subtype.ext
  funext z
  have h (r : Joint X) : (r.marginal ∅).val z = 1 := by
    simpa only [Fintype.sum_unique, Subsingleton.elim default z] using (r.marginal ∅).mass
  rw [h, h]

omit [Fintype V] [∀ i, Fintype (X i)] in
theorem pair_fibers (i j : V) (x y : ∀ i, X i) :
    restrictObservation id {i,j} x = restrictObservation id {i,j} y ↔
      (x i, x j) = (y i, y j) := by
  refine ⟨fun h => Prod.ext (congrFun h ⟨i, by simp⟩) (congrFun h ⟨j, by simp⟩), fun he => ?_⟩
  funext z
  obtain ⟨z,hz⟩ := z
  rcases Finset.mem_insert.mp hz with h | h
  · subst z
    exact congrArg Prod.fst he
  · obtain rfl := Finset.mem_singleton.mp h
    exact congrArg Prod.snd he

theorem marginal_of_pair (h : p.pair i j = q.pair i j) :
    p.marginal {i,j} = q.marginal {i,j} :=
  push_of_refinement (p := p) (q := q) (f := fun x => (x i,x j)) (g := restrictObservation id {i,j}) h
    (fun x y => (pair_fibers i j x y).mpr)

theorem H_pair (p : Joint X) (i j : V) : p.H {i,j} = (p.pair i j).entropy :=
  finiteEntropy_pushforward_eq_of_same_fibers p.val (restrictObservation id {i,j})
    (fun x => (x i, x j)) (pair_fibers i j)

def mutualInfo (p : Joint X) (i j : V) : ℝ :=
  (p.single i).entropy + (p.single j).entropy - (p.pair i j).entropy

def info (p : Joint X) (e : Edge G) : ℝ := p.mutualInfo e.src e.dst

end Law
end
end ETCore
