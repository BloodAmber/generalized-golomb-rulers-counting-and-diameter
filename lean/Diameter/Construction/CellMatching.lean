import Diameter.Construction.CellLift
noncomputable section
namespace RulerGrid
open Finset Real
variable {V B E : Type} [Fintype V] [DecidableEq V] [Fintype B] [Nonempty B]
variable {S : Finset E} {i j : E → V}

def matching (S : Finset E) (i j : E → V) :=
  (∀ e ∈ S, i e ≠ j e) ∧
  ∀ e ∈ S, ∀ f ∈ S, f ≠ e →
    i f ≠ i e ∧ i f ≠ j e ∧ j f ≠ i e ∧ j f ≠ j e

lemma avg_bernoulli {X : Type} [Fintype X] [Nonempty X] (F : X → ℝ)
    (hf : ∀ x, F x = 0 ∨ F x = 1) (t : ℝ) :
    avg (fun x => exp (t*F x)) ≤ exp ((exp t-1)*avg F) := by
  have h (x : X) : exp (t*F x) = 1+(exp t-1)*F x := by
    rcases hf x with h|h <;> simp [h]
  apply le_trans _ (add_one_le_exp _)
  simp only [avg,h,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  have hX := Nat.cast_pos (α:=ℝ) |>.mpr (Fintype.card_pos (α:=X))
  exact le_of_eq (by field_simp; ring)

theorem matching_exp (hm : matching S i j) (G : E → B → B → ℝ)
    (hg : ∀ e ∈ S, ∀ x y, G e x y = 0 ∨ G e x y = 1) (t : ℝ) :
    avg (fun σ : V → B => exp (t*∑ e ∈ S, G e (σ (i e)) (σ (j e)))) ≤
    exp ((exp t-1)*∑ e ∈ S, avg (fun σ : V → B => G e (σ (i e)) (σ (j e)))) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [avg_const]
  | @insert e S he ih =>
    have hs : matching S i j :=
      ⟨fun x hx => hm.1 _ (mem_insert_of_mem hx),
       fun x hx y hy => hm.2 _ (mem_insert_of_mem hx) _ (mem_insert_of_mem hy)⟩
    have hr := ih hs (fun x hx => hg x (mem_insert_of_mem hx))
    have hd := hm.1 e (mem_insert_self _ _)
    let F := fun σ : V → B => exp (t*∑ a ∈ S, G a (σ (i a)) (σ (j a)))
    have hi (v : V) (hv : v = i e ∨ v = j e) (σ : V → B) (b : B) :
        F (Function.update σ v b) = F σ := by
      unfold F
      congr 2
      apply sum_congr rfl
      intro a ha
      have hne : a ≠ e := by rintro rfl; contradiction
      obtain ⟨h1,h2,h3,h4⟩ := hm.2 e (mem_insert_self _ _) a (mem_insert_of_mem ha) hne
      rcases hv with rfl|rfl <;> simp [Function.update_of_ne,h1,h2,h3,h4]
    have hp := factor_pair _ _ hd (fun x y => exp (t*G e x y)) F
      (hi _ (Or.inl rfl)) (hi _ (Or.inr rfl))
    rw [← pair_avg _ _ hd (fun x y => exp (t*G e x y))] at hp
    simp only [sum_insert he,mul_add,exp_add]
    rw [hp]
    have hn : 0 ≤ avg F := by
      unfold avg F
      exact div_nonneg (sum_nonneg fun _ _ => (exp_pos _).le) (by positivity)
    exact mul_le_mul (avg_bernoulli _ (fun σ =>
      hg e (mem_insert_self _ _) (σ (i e)) (σ (j e))) t) hr hn (exp_pos _).le

end RulerGrid
#print axioms RulerGrid.matching_exp
