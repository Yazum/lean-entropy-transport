import Papers.EntropyTransport.Support.TransportComparison
import Papers.EntropyTransport.Support.LoadTests
import Papers.EntropyTransport.Support.TransportGibbs

open scoped Classical

namespace ETCore
noncomputable section

variable {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}
variable {w : Law (F →g G)} {c : ℝ}

structure Certificate (w : Law (F →g G)) (c : ℝ) : Prop where
  vertex : ∀ v, vertexLoad w v ≤ c
  edge : ∀ e, edgeLoad w e ≤ c
  information : InformationTransport w c

theorem Certificate.balanced (h : Certificate w c)
    (he : (Fintype.card (Edge F) : ℝ) = c * Fintype.card (Edge G)) :
    ∀ b, edgeLoad w b = c :=
  edgeLoad_balanced w h.edge he

theorem partitionTransport_iff_certificate (hF : ∀ i, ∃ j, F.Adj i j)
    (hG : ∀ i, ∃ j, G.Adj i j) :
    PartitionTransport w c ↔ Certificate w c :=
  ⟨fun h => ⟨h.vertex_load hF hG, h.edge_load, h.information⟩,
    fun h => h.information.partition hF hG h.edge⟩

theorem compares_iff_certificate [Nonempty V] (hc : 0 < c)
    (hF : ∀ i, ∃ j, F.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j) :
    Compares F G c ↔ ∃ w : Law (F →g G), Certificate w c := by
  rw [compares_iff_transport hc]
  exact exists_congr fun _ => partitionTransport_iff_certificate hF hG

theorem transport [Nonempty V] (F : SimpleGraph U) (G : SimpleGraph V) (hc : 0 < c)
    (hF : ∀ i, ∃ j, F.Adj i j) (hG : ∀ i, ∃ j, G.Adj i j) :
    (Compares F G c ↔ ∃ w : Law (F →g G), PartitionTransport w c) ∧
    (Compares F G c ↔ ∃ w : Law (F →g G), Certificate w c) ∧
    (∀ w : Law (F →g G), PartitionTransport w c ↔ Certificate w c) ∧
    (∀ w : Law (F →g G), w.val ∈ feasible F G c ↔ Certificate w c) ∧
    IsClosed (feasible F G c) ∧ Convex ℝ (feasible F G c) ∧
    (∀ w : Law (F →g G), Certificate w c →
      (Fintype.card (Edge F) : ℝ) = c * Fintype.card (Edge G) →
      ∀ b, edgeLoad w b = c) :=
  ⟨compares_iff_transport hc, compares_iff_certificate hc hF hG,
    fun _ => partitionTransport_iff_certificate hF hG,
    fun w => (mem_feasible w).trans (partitionTransport_iff_certificate hF hG),
    feasible_closed F G c, feasible_convex F G c, fun _ hw => hw.balanced⟩

end
end ETCore
