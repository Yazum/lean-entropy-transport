import Papers.EntropyTransport.SwitchLaw

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore
namespace Switch

variable {U V : Type} [Fintype V] [Fintype U]
abbrev Pattern (V : Type) := V → Bool
abbrev Reports (V A : Type) [Fintype V] [Fintype A] := Joint (fun _ : V => Bool × A)
variable (A : Type) [Fintype A] [Nonempty A]
variable {K : Pattern V → Type} [∀ s, Fintype (K s)]

def emit (g : ∀ s, V → K s) (z : Σ s, K s → A) : V → Bool × A :=
  fun i => (z.1 i, z.2 (g z.1 i))

def broadcast (q : Law (Pattern V)) (g : ∀ s, V → K s) : Reports V A :=
  (mix q (fun s => Law.uniform (K s → A))).push (emit A g)

theorem broadcast_expect (q : Law (Pattern V)) (g : ∀ s, V → K s) (f : (V → Bool × A) → ℝ) :
    (broadcast A q g).expect f =
      q.expect (fun s => (Law.uniform (K s → A)).expect fun x => f fun i => (s i,x (g s i))) := by
  rw [broadcast,Law.expect_push,mix_expect]
  rfl

theorem broadcast_entropy (q : Law (Pattern V)) (g : ∀ s, V → K s)
    (h : ∀ s, Function.Surjective (g s)) :
    (broadcast A q g).entropy =
      q.entropy + q.expect fun s => (Fintype.card (K s) : ℝ) * Real.log (Fintype.card A) := by
  have hi : Function.Injective (emit A g) := by
    rintro ⟨s,x⟩ ⟨t,y⟩ he
    have hst : s = t := funext fun i => congrArg Prod.fst (congrFun he i)
    subst t
    have hxy : x = y := by
      funext k
      obtain ⟨i,rfl⟩ := h s k
      exact congrArg Prod.snd (congrFun he i)
    rw [hxy]
  rw [broadcast, Law.entropy_push_injective _ hi, mix_entropy]
  simp only [Law.uniform_entropy,Fintype.card_fun,Nat.cast_pow,Real.log_pow]

def channel (s : Pattern V) (i : V) : Option V := if s i then none else some i

def model (V : Type) [Fintype V] : Reports V A :=
  broadcast A (Law.uniform (Pattern V)) channel

local instance (priority := 2000) dec (α : Type) : DecidableEq α :=
  fun a b => Classical.propDecidable (a = b)

theorem model_pull {f : U → V} (hf : Function.Injective f) :
    (model A V).pull f = model A U := by
  apply law_ext
  intro F
  rw [Law.pull, Law.expect_push,model,model,broadcast_expect,broadcast_expect,
    ← restrict_uniform Bool hf,Law.expect_push]
  apply Law.expect_congr
  intro s _
  rw [Function.comp_apply,← restrict_uniform A (Option.map_injective hf), Law.expect_push]
  simp only [Function.comp_apply, channel]
  congr 1
  funext x
  congr 1
  funext i
  by_cases h : s (f i) = true <;> simp [h]

theorem model_entropy (V : Type) [Fintype V] :
    (model A V).entropy =
      (Law.uniform (Pattern V)).entropy +
      (Law.uniform (Pattern V)).expect fun s =>
        (Fintype.card (Set.range (channel s)) : ℝ) * Real.log (Fintype.card A) := by
  let g := fun s : Pattern V => Set.rangeFactorization (channel s)
  have he : model A V = broadcast A (Law.uniform (Pattern V)) g := by
    apply law_ext
    intro F
    rw [model,broadcast_expect,broadcast_expect]
    apply Law.expect_congr
    intro s _
    rw [← restrict_uniform A (Subtype.val_injective (p := (· ∈ Set.range (channel s)))),
      Law.expect_push]
    rfl
  rw [he]
  exact broadcast_entropy A _ g (fun s => Set.rangeFactorization_surjective)
end Switch

#print axioms Switch.broadcast_entropy
#print axioms Switch.model_pull
#print axioms Switch.model_entropy
end
end EntropyTransport
