import Diameter.Grid.CellDual

noncomputable section
namespace RulerGrid
open Finset Real
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [Nonempty B]

def avg {X : Type} [Fintype X] (F : X → ℝ) := (∑ x, F x) / Fintype.card X

lemma avg_sum {I X : Type} [Fintype X] (S : Finset I) (F : I → X → ℝ) :
    avg (fun x => ∑ i ∈ S, F i x) = ∑ i ∈ S, avg (F i) := by
  unfold avg
  rw [sum_comm,sum_div]

lemma avg_const {X : Type} [Fintype X] [Nonempty X] (a : ℝ) :
    avg (fun _ : X => a) = a := by
  simp only [avg,sum_const,card_univ,nsmul_eq_mul]
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (Fintype.card_pos (α:=X))
  field_simp

def redraw (i : V) : ((V → B) × B) ≃ ((V → B) × B) :=
  Equiv.mk (fun p => (Function.update p.1 i p.2,p.1 i))
    (fun p => (Function.update p.1 i p.2,p.1 i))
    (by intro p; simp) (by intro p; simp)

lemma resample (i : V) (F : (V → B) → ℝ) :
    avg F = avg (fun σ => avg (fun x => F (Function.update σ i x))) := by
  have he := Equiv.sum_comp (redraw (B:=B) i) (fun p => F p.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  simp only [redraw,Equiv.coe_fn_mk,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at he
  unfold avg
  rw [← sum_div,he]
  have hb := Nat.cast_pos (α:=ℝ) |>.mpr (Fintype.card_pos (α:=B))
  rw [mul_div_cancel_left₀ _ hb.ne']

lemma factor_pair (i j : V) (hij : i ≠ j) (G : B → B → ℝ) (F : (V → B) → ℝ)
    (hi : ∀ σ b, F (Function.update σ i b) = F σ)
    (hj : ∀ σ b, F (Function.update σ j b) = F σ) :
    avg (fun σ => G (σ i) (σ j)*F σ) =
      avg (fun x => avg (G x))*avg F := by
  rw [resample i,resample j (fun σ => avg (fun x =>
    G (Function.update σ i x i) (Function.update σ i x j)*F (Function.update σ i x)))]
  simp only [hi,hj,Function.update_self,Function.update_of_ne hij.symm]
  unfold avg
  simp only [← sum_mul,← sum_div]
  have ht : (∑ y, ∑ x, G x y) = ∑ x, ∑ y, G x y := sum_comm
  rw [ht,← mul_sum]
  ring

lemma pair_avg (i j : V) (hij : i ≠ j) (G : B → B → ℝ) :
    avg (fun σ : V → B => G (σ i) (σ j)) = avg (fun x => avg (G x)) := by
  simpa [avg_const] using factor_pair i j hij G (fun _ => 1) (by simp) (by simp)

end RulerGrid
#print axioms RulerGrid.factor_pair
#print axioms RulerGrid.pair_avg
