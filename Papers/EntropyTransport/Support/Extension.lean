import Papers.EntropyTransport.Support.Product

open scoped Classical

namespace ETCore
noncomputable section

variable {I : Type*} [Fintype I] {X : I → Type*} [∀ i, Fintype (X i)]
variable {G : SimpleGraph I}

namespace Law

theorem continuous_pair (i j : I) :
    Continuous (fun p : Joint X => p.pair i j) :=
  continuous_push (fun x : (∀ i, X i) => (x i, x j))

def marginalCost (p : Joint X) (μ : ∀ i, Law (X i)) : ℝ :=
  ∑ i, ((p.single i).entropy + (p.single i).kl (μ i))

theorem kl_add_entropy {p : Joint X} {μ : ∀ i, Law (X i)}
    (h : p.Supported (independent μ)) :
    p.kl (independent μ) + p.entropy = p.marginalCost μ := by
  rw [kl_independent h, totalCorrelation, marginalCost, Finset.sum_add_distrib]
  ring

end Law

namespace EdgeTables

variable {β : EdgeTables G X} {μ : ∀ i, Law (X i)}

theorem compact_extensions (β : EdgeTables G X) : IsCompact β.extensions := by
  have he : β.extensions =
      ⋂ i, ⋂ j, ⋂ h : G.Adj i j, {p : Joint X | p.pair i j = β i j h} := by
    ext p
    simp only [mem_extensions, Set.mem_iInter, Set.mem_setOf_eq]
  rw [he]
  exact IsClosed.isCompact (isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun h => isClosed_eq (Law.continuous_pair i j)
      (continuous_const (y := β i j h)))

def maxEntropy (β : EdgeTables G X) : ℝ := sSup (Law.entropy '' β.extensions)

def cost (β : EdgeTables G X) (μ : ∀ i, Law (X i)) : ℝ :=
  sInf ((fun p => p.kl (Law.independent μ)) '' β.extensions)

theorem Compatible.entropy_attained (h : β.Compatible) :
    ∃ p ∈ β.extensions, p.entropy = β.maxEntropy ∧
      ∀ q ∈ β.extensions, q.entropy ≤ p.entropy := by
  obtain ⟨p, hp, he⟩ := β.compact_extensions.exists_isMaxOn h Law.continuous_entropy.continuousOn
  refine ⟨p, hp, ?_, fun _ hq => he hq⟩
  apply Eq.symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨p, hp, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact he hq

theorem Compatible.cost_attained (h : β.Compatible) (hμ : ∀ i, (μ i).Positive) :
    ∃ p ∈ β.extensions, p.kl (Law.independent μ) = β.cost μ ∧
      ∀ q ∈ β.extensions, p.kl (Law.independent μ) ≤ q.kl (Law.independent μ) := by
  obtain ⟨p, hp, he⟩ := β.compact_extensions.exists_isMinOn h
    (Law.continuous_kl (Law.independent_positive hμ)).continuousOn
  refine ⟨p, hp, ?_, fun _ hq => he hq⟩
  apply Eq.symm
  apply IsLeast.csInf_eq
  refine ⟨⟨p, hp, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact he hq

theorem entropy_le {p : Joint X} (hp : p ∈ β.extensions) :
    p.entropy ≤ β.maxEntropy := by
  obtain ⟨q, _, hq, hmax⟩ := Compatible.entropy_attained (β := β) ⟨p, hp⟩
  exact (hmax p hp).trans_eq hq

theorem cost_le {p : Joint X} (hp : p ∈ β.extensions) (hμ : ∀ i, (μ i).Positive) :
    β.cost μ ≤ p.kl (Law.independent μ) := by
  obtain ⟨q, _, hq, hmin⟩ := Compatible.cost_attained (β := β) ⟨p, hp⟩ hμ
  exact hq.symm.le.trans (hmin p hp)

theorem marginalCost_eq {p q : Joint X} (hp : p ∈ β.extensions) (hq : q ∈ β.extensions)
    (hG : ∀ i, ∃ j, G.Adj i j) (μ : ∀ i, Law (X i)) :
    p.marginalCost μ = q.marginalCost μ := by
  unfold Law.marginalCost
  rw [show p.single = q.single from funext (single_eq hp hq hG)]

theorem cost_add_maxEntropy {p : Joint X} (hp : p ∈ β.extensions)
    (hG : ∀ i, ∃ j, G.Adj i j) (hμ : ∀ i, (μ i).Positive) :
    β.cost μ + β.maxEntropy = p.marginalCost μ := by
  have h : β.Compatible := ⟨p, hp⟩
  have he (q : Joint X) (hq : q ∈ β.extensions) :
      q.kl (Law.independent μ) + q.entropy = p.marginalCost μ :=
    (Law.kl_add_entropy ((Law.independent_positive hμ).supports q)).trans
      (marginalCost_eq hq hp hG μ)
  obtain ⟨q, hq, hq', _⟩ := h.entropy_attained
  obtain ⟨r, hr, hr', _⟩ := h.cost_attained hμ
  exact le_antisymm
    ((add_le_add (cost_le hq hμ) hq'.symm.le).trans_eq (he q hq))
    ((he r hr).symm.le.trans (add_le_add hr'.le (entropy_le hr)))

theorem extension_gap {p : Joint X} (hp : p ∈ β.extensions)
    (hG : ∀ i, ∃ j, G.Adj i j) (hμ : ∀ i, (μ i).Positive) :
    p.kl (Law.independent μ) - β.cost μ = β.maxEntropy - p.entropy := by
  linarith only [cost_add_maxEntropy hp hG hμ,
    Law.kl_add_entropy ((Law.independent_positive hμ).supports p)]

end EdgeTables

end
end ETCore
