import Papers.EntropyTransport.Recode

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore
namespace Switch

variable {U V : Type} [Fintype V] [Fintype U]

def alphabet (i j : ℕ) (h : i+j = 2) :
    ((Bool × Word i) × (Bool × Word j)) ≃ Fin 16 :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod,Fintype.card_fin,Word,Fintype.card_fun,Fintype.card_bool]
    rw [mul_mul_mul_comm,← pow_add,h]
    norm_num)

def joint (V : Type) [Fintype V] (i j : ℕ) (h : i+j = 2) : ArrayLaw V (Fin 16) :=
  recode (alphabet i j h) ((B V i).bundle (B V j))

abbrev plus (V : Type) [Fintype V] := joint V 0 2 rfl
abbrev minus (V : Type) [Fintype V] := joint V 1 1 rfl

theorem joint_pull {f : U → V} (hf : Function.Injective f) {i j : ℕ} (h : i+j = 2) :
    (joint V i j h).pull f = joint U i j h := by
  rw [joint,joint, recode_pull,pull_bundle]
  unfold B
  rw [model_pull _ hf,model_pull _ hf]

theorem joint_single (v : V) {i j : ℕ} (h : i+j = 2) :
    (joint V i j h).single v = Law.uniform (Fin 16) := by
  apply recode_single
  rw [Law.bundle_single]
  unfold B
  rw [model_single,model_single,Law.tensor_uniform]

theorem joint_entropy (V : Type) [Fintype V] {i j : ℕ} (h : i+j = 2) :
    (joint V i j h).entropy = (B V i).entropy + (B V j).entropy := by
  rw [joint,recode,Law.relabel_entropy,Law.bundle_entropy]

theorem same_entropy (V : Type) [Fintype V] : (plus V).entropy = (minus V).entropy := by
  rw [plus,minus,joint_entropy,joint_entropy]
  unfold B
  rw [model_entropy, model_entropy, model_entropy]
  simp only [Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat, Real.log_pow, Law.expect,
    ETBase.finiteExpectation]
  conv_lhs => rw [add_add_add_comm]
  conv_rhs => rw [add_add_add_comm]
  congr 1
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  norm_num
  ring

attribute [local instance 2000] dec

theorem restrict_H {D : Type} [Fintype D] (p : ArrayLaw V D) (S : Finset V) :
    p.H S = (p.pull (fun i : S => i.val)).entropy := by
  unfold Law.H Law.marginal Law.pull Law.entropy Law.push
  simp only
  congr!

theorem joint_H (S : Finset V) {i j : ℕ} (h : i+j = 2) :
    (joint V i j h).H S = (joint S i j h).entropy := by
  have he := joint_pull (U := S) (V := V) (f := fun a : S => a.val)
    Subtype.val_injective h
  rw [restrict_H, he]

theorem same_vector (S : Finset V) : (plus V).H S = (minus V).H S := by
  exact (joint_H S (i := 0) (j := 2) rfl).trans ((same_entropy S).trans
    (joint_H S (i := 1) (j := 1) rfl).symm)
end Switch

#print axioms Switch.joint_pull
#print axioms Switch.joint_single
#print axioms Switch.same_vector
end
end EntropyTransport
