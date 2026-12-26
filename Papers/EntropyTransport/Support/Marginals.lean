import Papers.EntropyTransport.Support.Law
import Mathlib.Combinatorics.SimpleGraph.Maps

open scoped Classical
open ETBase

namespace ETCore
noncomputable section

variable {I J K : Type*} {X : I → Type*} [∀ i, Fintype (X i)]

abbrev EdgeTables (G : SimpleGraph I) (X : I → Type*) [∀ i, Fintype (X i)] :=
  ∀ i j, G.Adj i j → Law (X i × X j)

namespace EdgeTables

variable {G : SimpleGraph I} {F : SimpleGraph J} {H : SimpleGraph K}

def pull (β : EdgeTables G X) (φ : F →g G) : EdgeTables F (fun u => X (φ u)) :=
  fun u v huv => β (φ u) (φ v) (φ.map_adj huv)

theorem pull_comp (β : EdgeTables G X) (φ : F →g G) (ψ : H →g F) :
    (β.pull φ).pull ψ = β.pull (φ.comp ψ) := rfl

end EdgeTables

variable [Fintype I] [Fintype J] [Fintype K]
variable {G : SimpleGraph I} {F : SimpleGraph J}

abbrev Joint (X : I → Type*) [∀ i, Fintype (X i)] := Law (∀ i, X i)

namespace Law

def single (p : Joint X) (i : I) : Law (X i) := p.push (fun x => x i)

def pair (p : Joint X) (i j : I) : Law (X i × X j) :=
  p.push (fun x => (x i, x j))

def tables (p : Joint X) (G : SimpleGraph I) : EdgeTables G X :=
  fun i j _ => p.pair i j

def marginal (p : Joint X) (s : Finset I) : Law (∀ i : s, X i.val) :=
  p.push (restrictObservation id s)

@[simp] theorem pair_fst (p : Joint X) (i j : I) :
    (p.pair i j).push Prod.fst = p.single i := p.push_push _ _

@[simp] theorem pair_snd (p : Joint X) (i j : I) :
    (p.pair i j).push Prod.snd = p.single j := p.push_push _ _

theorem pair_swap (p : Joint X) (i j : I) :
    (p.pair i j).push Prod.swap = p.pair j i := p.push_push _ _

def pull (p : Joint X) (φ : J → I) : Joint (fun j => X (φ j)) :=
  p.push (fun x j => x (φ j))

@[simp] theorem pull_single (p : Joint X) (φ : J → I) (u : J) :
    (p.pull φ).single u = p.single (φ u) := p.push_push _ _

@[simp] theorem pull_pair (p : Joint X) (φ : J → I) (u v : J) :
    (p.pull φ).pair u v = p.pair (φ u) (φ v) := p.push_push _ _

theorem tables_pull (p : Joint X) (φ : F →g G) :
    (p.pull φ).tables F = (p.tables G).pull φ := by
  funext u v _
  exact p.pull_pair φ u v

end Law

namespace EdgeTables

def extensions (β : EdgeTables G X) : Set (Joint X) := {p | p.tables G = β}

def Compatible (β : EdgeTables G X) : Prop := β.extensions.Nonempty

theorem mem_extensions {β : EdgeTables G X} {p : Joint X} :
    p ∈ β.extensions ↔ ∀ i j (h : G.Adj i j), p.pair i j = β i j h := by
  change p.tables G = β ↔ _
  simp only [funext_iff, Law.tables]

theorem pull_mem {β : EdgeTables G X} {p : Joint X}
    (hp : p ∈ β.extensions) (φ : F →g G) : p.pull φ ∈ (β.pull φ).extensions :=
  (p.tables_pull φ).trans (congrArg (fun t : EdgeTables G X => t.pull φ) hp)

theorem Compatible.pull {β : EdgeTables G X} (h : β.Compatible) (φ : F →g G) :
    (β.pull φ).Compatible := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.pull φ, pull_mem hp φ⟩

theorem Compatible.transpose {β : EdgeTables G X} (h : β.Compatible)
    {i j : I} (e : G.Adj i j) : (β i j e).push Prod.swap = β j i e.symm := by
  obtain ⟨p, hp⟩ := h
  rw [← mem_extensions.mp hp i j e, ← mem_extensions.mp hp j i e.symm, Law.pair_swap]

theorem single_eq {β : EdgeTables G X} {p q : Joint X}
    (hp : p ∈ β.extensions) (hq : q ∈ β.extensions)
    (hG : ∀ i, ∃ j, G.Adj i j) (i : I) : p.single i = q.single i := by
  obtain ⟨j, e⟩ := hG i
  rw [← Law.pair_fst p i j, ← Law.pair_fst q i j, mem_extensions.mp hp i j e,
    mem_extensions.mp hq i j e]

theorem pair_pos {β : EdgeTables G X} {p : Joint X} (hp : p ∈ β.extensions)
    {i j : I} (e : G.Adj i j) {x : ∀ i, X i} (hx : 0 < p.val x) :
    0 < (β i j e).val (x i, x j) := by
  rw [← mem_extensions.mp hp i j e]
  exact (p.push_apply_pos_iff _ _).mpr ⟨x, rfl, hx⟩

end EdgeTables

end
end ETCore
