import Papers.EntropyTransport.Support.TypedSampling
import Papers.EntropyTransport.Support.KernelBridge

open scoped Classical Topology
open MeasureTheory Filter ETBase ETKernel

namespace ETCore
noncomputable section

structure Network where
  V : Type
  L : Type
  [vertices : Fintype V]
  [labels : Fintype L]
  ends : L → Sym2 V
  loopless : ∀ l, ¬(ends l).IsDiag

attribute [instance] Network.vertices Network.labels

def asKernel (W : Graphon) : SymmetricKernel unitInterval := ⟨W.val, W.symm⟩

namespace Network

variable {U T : Type} [Fintype U]

def ofGraph (G : SimpleGraph U) : Network where
  V := U
  L := Edge G
  ends := Subtype.val
  loopless e := G.not_isDiag_of_mem_edgeSet e.property

def graph (N : Network) := SimpleGraph.fromEdgeSet (Set.range N.ends)

theorem mem_graph (N : Network) (l : N.L) : N.ends l ∈ N.graph.edgeSet := by
  rw [graph, SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨⟨l,rfl⟩, N.loopless l⟩

def weight (N : Network) (K : SymmetricKernel T) (x : N.V → T) :=
  ∏ l, K.edgeValue x (N.ends l)

theorem weight_nonneg (N : Network) {K : SymmetricKernel T} (h0 : ∀ a b, 0 ≤ K a b)
    (x : N.V → T) : 0 ≤ N.weight K x :=
  Finset.prod_nonneg fun _ _ => K.edgeValue_nonneg h0 x _

theorem weight_le_one (N : Network) {K : SymmetricKernel T} (h0 : ∀ a b, 0 ≤ K a b)
    (h1 : ∀ a b, K a b ≤ 1) (x : N.V → T) : N.weight K x ≤ 1 := by
  have h (e : Sym2 N.V) : K.edgeValue x e ≤ 1 := by
    induction e using Sym2.inductionOn with
    | hf u v => exact h1 _ _
  exact Finset.prod_le_one (fun _ _ => K.edgeValue_nonneg h0 x _) fun _ _ => h _

def density (N : Network) (W : Graphon) : ℝ :=
  ∫ x, N.weight (asKernel W) x ∂Sampling.samples (volume : Measure unitInterval) N.V

theorem integrable (N : Network) (W : Graphon) :
    Integrable (N.weight (asKernel W)) (Sampling.samples (volume : Measure unitInterval) N.V) := by
  have hm : AEStronglyMeasurable (N.weight (asKernel W))
      (Sampling.samples (volume : Measure unitInterval) N.V) :=
    Finset.aestronglyMeasurable_fun_prod Finset.univ fun l _ =>
      W.edgeValue_aestronglyMeasurable N.graph _ (N.mem_graph l)
  exact (integrable_const (1 : ℝ)).mono' hm (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (N.weight_nonneg (K := asKernel W) W.nonneg x)]
    exact N.weight_le_one (K := asKernel W) W.nonneg W.le_one x)

theorem density_simple (N : Network) (h : Function.Injective N.ends) (W : Graphon) :
    N.density W = W.homDensity N.graph := by
  have hi : Function.Bijective (fun l => (⟨N.ends l, N.mem_graph l⟩ : Edge N.graph)) := by
    refine ⟨fun _ _ he => h (congrArg Subtype.val he), ?_⟩
    intro e
    have hs : N.graph.edgeSet ⊆ Set.range N.ends := by
      rw [graph, SimpleGraph.edgeSet_fromEdgeSet]
      exact Set.diff_subset
    obtain ⟨l, hl⟩ := hs e.property
    exact ⟨l, Subtype.ext hl⟩
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  rw [Graphon.edgeProduct, Finset.prod_subtype (p := fun e => e ∈ N.graph.edgeSet)
    N.graph.edgeFinset (fun _ => SimpleGraph.mem_edgeFinset) _]
  exact Fintype.prod_equiv (Equiv.ofBijective _ hi) _ _ fun _ => rfl

theorem ofGraph_density (G : SimpleGraph U) (W : Graphon) :
    (ofGraph G).density W = W.homDensity G := by
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  exact (Finset.prod_subtype (p := fun e => e ∈ G.edgeSet) G.edgeFinset
    (fun _ => SimpleGraph.mem_edgeFinset) (W.edgeValue x)).symm

def finite (N : Network) [Fintype T] [Nonempty T] (K : SymmetricKernel T) : ℝ :=
  (Law.independent (fun _ : N.V => Law.uniform T)).expect (N.weight K)

theorem finite_pullback (N : Network) [Fintype T] [Nonempty T] (W : Graphon) (x : T → unitInterval) :
    N.finite ((asKernel W).pullback x) = Sampling.average (N.weight (asKernel W)) x := by
  rw [← Sampling.uniform_average]
  unfold finite
  refine Law.expect_congr _ fun y _ => ?_
  exact Finset.prod_congr rfl fun l _ => SymmetricKernel.edgeValue_pullback _ _ _ _

theorem approximate {I : Type} [Fintype I] (N : I → Network) (W : Graphon) :
    ∃ K : ∀ n : ℕ, SymmetricKernel (Fin (n+1)),
      (∀ n a b, 0 ≤ K n a b) ∧ (∀ n a b, K n a b ≤ 1) ∧
      ∀ i, Tendsto (fun n => (N i).finite (K n)) atTop (𝓝 ((N i).density W)) := by
  obtain ⟨x, hx⟩ := Sampling.simultaneous (J := fun i => (N i).V)
    (fun i => (N i).weight (asKernel W)) (fun i => (N i).integrable W)
    (fun i => ⟨1, fun y => by
      rw [abs_of_nonneg ((N i).weight_nonneg (K := asKernel W) W.nonneg y)]
      exact (N i).weight_le_one (K := asKernel W) W.nonneg W.le_one y⟩)
  refine ⟨fun n => (asKernel W).pullback (x n), fun _ _ _ => W.nonneg _ _,
    fun _ _ _ => W.le_one _ _, fun i => ?_⟩
  simp_rw [finite_pullback]
  exact hx i

end Network
end
end ETCore
