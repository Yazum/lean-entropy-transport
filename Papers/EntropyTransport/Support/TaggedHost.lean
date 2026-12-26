import Papers.EntropyTransport.Support.TypeBounds
import Papers.EntropyTransport.Support.Extension
import Papers.EntropyTransport.Support.FiniteGraphProfiles

open scoped Classical
open ETBase

namespace ETCore
noncomputable section

variable {I U J : Type} {X : I → Type} [Fintype J]

abbrev Tagged (w : J → ∀ i, X i) := Σ i, WordTypeClass (fun t => w t i)

namespace Tagged

variable {G : SimpleGraph I} {F : SimpleGraph U} {w : J → ∀ i, X i}

def graph (G : SimpleGraph I) (w : J → ∀ i, X i) : SimpleGraph (Tagged w) where
  Adj a b := G.Adj a.1 b.1 ∧
    code (fun t => (a.2.val t, b.2.val t)) = code (fun t => (w t a.1, w t b.1))
  symm a b h := by
    obtain ⟨σ, hσ⟩ := (code_eq_iff_perm _ _).mp h.2
    exact ⟨h.1.symm, (code_eq_iff_perm _ _).mpr
      ⟨σ, funext fun t => congrArg Prod.swap (congrFun hσ t)⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

def project (G : SimpleGraph I) (w : J → ∀ i, X i) : graph G w →g G :=
  ⟨Sigma.fst, fun h => h.1⟩

def select (G : SimpleGraph I) (v : WordTypeClass w) : G →g graph G w where
  toFun i := ⟨i, typeClassMap w (fun x => x i) v⟩
  map_rel' := by
    intro i j h
    obtain ⟨σ, hσ⟩ := (mem_wordTypeClass_iff w v.val).mp v.property
    refine ⟨h, (code_eq_iff_perm _ _).mpr ⟨σ, ?_⟩⟩
    funext t
    exact congrArg (fun x : ∀ i, X i => (x i, x j)) (congrFun hσ t)

theorem project_select (G : SimpleGraph I) (v : WordTypeClass w) (i : I) :
    project G w (select G v i) = i := rfl

def induced (G : SimpleGraph I) (v : WordTypeClass w) : G ↪g graph G w where
  toFun := select G v
  inj' := Function.LeftInverse.injective (project_select G v)
  map_rel_iff' := ⟨fun h => (project G w).map_adj h, fun h => (select G v).map_adj h⟩

theorem select_injective (G : SimpleGraph I) :
    Function.Injective (select (w := w) G) := by
  intro v v' he
  apply Subtype.ext
  funext t i
  have hv := DFunLike.congr_fun he i
  have hv' : typeClassMap w (fun x => x i) v = typeClassMap w (fun x => x i) v' :=
    (Sigma.mk.inj hv).2 |> eq_of_heq
  exact congrFun (congrArg Subtype.val hv') t

theorem lower (G : SimpleGraph I) (w : J → ∀ i, X i) [Fintype I] :
    Fintype.card (WordTypeClass w) ≤ homCount G (graph G w) := by
  rw [homCount_eq_card]
  exact Fintype.card_le_of_injective _ (select_injective G)

def labels (f : F →g graph G w) : F →g G := (project G w).comp f

def array (f : F →g graph G w) (t : J) (u : U) : X (labels f u) := (f u).2.val t

variable [Fintype U] [Fintype I] [∀ i, Fintype (X i)] [Nonempty J]

theorem array_mem (f : F →g graph G w) :
    empirical (array f) ∈ (((empirical w).tables G).pull (labels f)).extensions := by
  apply EdgeTables.mem_extensions.mpr
  intro u v h
  change (empirical (array f)).pair u v = (empirical w).pair (labels f u) (labels f v)
  rw [Law.pair, Law.pair, empirical_push, empirical_push, empirical_eq_iff]
  exact (f.map_adj h).2

def encode (f : F →g graph G w) :
    Σ φ : F →g G, {v : J → ∀ u, X (φ u) //
      empirical v ∈ (((empirical w).tables G).pull φ).extensions} :=
  ⟨labels f, array f, array_mem f⟩

theorem encode_injective : Function.Injective (encode (F := F) (G := G) (w := w)) := by
  intro f g he
  let forget : Tagged w → Σ i, J → X i := fun a => ⟨a.1, a.2.val⟩
  have hi : Function.Injective forget := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    obtain ⟨rfl, hxy⟩ := Sigma.mk.inj h
    exact congrArg (Sigma.mk i) (Subtype.ext (eq_of_heq hxy))
  apply DFunLike.ext
  intro u
  apply hi
  exact congrArg (fun a : Σ φ : F →g G, {v : J → ∀ u, X (φ u) //
      empirical v ∈ (((empirical w).tables G).pull φ).extensions} =>
    (⟨a.1 u, fun t => a.2.val t u⟩ : Σ i, J → X i)) he

theorem upper (F : SimpleGraph U) (G : SimpleGraph I) (w : J → ∀ i, X i) :
    homCount F (graph G w) ≤
      ∑ φ : F →g G, Fintype.card {v : J → ∀ u, X (φ u) //
        empirical v ∈ (((empirical w).tables G).pull φ).extensions} := by
  rw [homCount_eq_card, ← Fintype.card_sigma]
  exact Fintype.card_le_of_injective _ encode_injective

end Tagged
end
end ETCore
