import Papers.EntropyTransport.SwitchFit

namespace EntropyTransport
open Finset
open scoped Classical
noncomputable section

open ETCore ETCore.Forest
namespace Switch
variable {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} {G : SimpleGraph V}
variable (A : Type) [Fintype A] [Nonempty A]
def dataOf (x : U → Bool × A) : U → A := fun i => (x i).2

theorem supported (φ : F →g G) {p : Reports U A}
    (hp : p ∈ ((model A V).tables G |>.pull φ).extensions)
    (x : U → Bool × A) (hx : 0 < p.val x) :
    Agrees (active F (flags A x)) (dataOf A x) := by
  intro e he
  have ht := (mem_filter.mp he).2
  letI : DecidableEq (Option V) := dec _
  have hpos := EdgeTables.pair_pos hp e.adj hx
  change 0 < ((model A V).pair (φ e.src) (φ e.dst)).val (x e.src,x e.dst) at hpos
  rw [Law.pair,model,broadcast,Law.push_push, Law.push_apply_pos_iff] at hpos
  obtain ⟨⟨s,y⟩, h, _⟩ := hpos
  change ((s (φ e.src),y (channel s (φ e.src))),(s (φ e.dst),y (channel s (φ e.dst)))) =
    (x e.src,x e.dst) at h
  obtain ⟨hl,hr⟩ := Prod.mk.inj h
  have hs : s (φ e.src) = true := (congrArg Prod.fst hl).trans ht.1
  have hd : s (φ e.dst) = true := (congrArg Prod.fst hr).trans ht.2
  unfold dataOf
  rw [← hl,← hr]
  simp [channel,hs,hd]

theorem extension_le (φ : F →g G) {p : Reports U A}
    (hp : p ∈ ((model A V).tables G |>.pull φ).extensions) :
    p.entropy ≤ (p.push (flags A)).entropy +
      (p.push (flags A)).expect (fun s => (cc (active F s) : ℝ) * Real.log (Fintype.card A)) := by
  have hinj : Function.Injective (fun x : U → Bool × A => (dataOf A x, flags A x)) := by
    intro x y h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact funext fun i => Prod.ext (congrFun h₂ i) (congrFun h₁ i)
  rw [← p.entropy_push_injective hinj, Law.entropy_chain]
  refine add_le_add le_rfl (Finset.sum_le_sum ?_)
  intro s _
  by_cases hs : (p.push (flags A)).val s = 0
  · simp [hs]
  apply mul_le_mul_of_nonneg_left _ ((p.push (flags A)).nonneg _)
  let r := p.given (dataOf A) (flags A) s hs
  have supp (y : U → A) (hy : 0 < r.val y) :
      ∃ a : Labels (active F s) A, a.val = y := by
    have hpos : 0 < (p.push fun x => (dataOf A x,flags A x)).val (y,s) := by
      rw [Law.joint_eq_mul_cond]
      exact mul_pos (((p.push (flags A)).nonneg _).lt_of_ne (Ne.symm hs)) hy
    obtain ⟨x,h,hx⟩ := (p.push_apply_pos_iff _ _).mp hpos
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨⟨_, supported A φ hp x hx⟩, rfl⟩
  have he := (r.entropy_le_log_image (fun a : Labels (active F s) A => a.val) supp).2
  rw [← Nat.card_eq_fintype_card, labels_card,Nat.cast_pow,Real.log_pow] at he
  exact he
end Switch

#print axioms Switch.supported
#print axioms Switch.extension_le
end
end EntropyTransport
