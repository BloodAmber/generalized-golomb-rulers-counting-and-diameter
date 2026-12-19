import Probability.Concentration.WindowBet
import Diameter.Superlinear.WindowSnoc

open Superlinear Real Finset
namespace RulerScaling
noncomputable section

def residual (T : ℕ) (b : ℕ → ℝ) (d : ℕ) (t : ℝ) (g : List ℕ) :=
  match pending g with
  | none => 0
  | some (x,y) => pendingLog T b d t x y

def energy (T : ℕ) (b : ℕ → ℝ) (d : ℕ) (t : ℝ) (g : List ℕ) :=
  (t*(fullWindows d g:ℝ) + residual T b d t g -
    (exp t-1)*(g.dropLast.map (startMean T b d)).sum)/2

variable {T : ℕ} {b : ℕ → ℝ} {t : ℝ}
local notation "I" => Icc 1 (T-1)
local notation "P" => transitionKernel T b

lemma Regular.residual_nn (r : Regular T b) (d : ℕ) (ht : 0 ≤ t)
    (g : List ℕ) (hg : ∀ i ∈ g, i ∈ I) : 0 ≤ residual T b d t g := by
  induction g using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton g y _ =>
    induction g using List.reverseRecOn with
    | nil => exact le_rfl
    | append_singleton g x _ =>
      have hy := hg y (by simp)
      rw [List.append_assoc]
      simp only [List.cons_append,List.nil_append,residual,pending_snoc]
      exact r.pending_nn d x hy ht

lemma exp_avg (u v : ℝ) : exp ((u+v)/2) ≤ (exp u + exp v)/2 := by
  rw [add_div,exp_add]
  have h (x : ℝ) : exp (x/2)^2 = exp x := by
    rw [sq,← exp_add,add_halves]
  nlinarith [sq_nonneg (exp (u/2)-exp (v/2)),h u,h v]

theorem Regular.energy_step (r : Regular T b) (d : ℕ) (ht : 0 ≤ t)
    (g : List ℕ) (y : ℕ) (hg : ∀ i ∈ g++[y], i ∈ I) :
    (∑ z ∈ I, P y z * exp (energy T b d t (g++[y]++[z]) -
      energy T b d t (g++[y]))) ≤ 1 := by
  have hy := hg y (by simp)
  let u := fun z => t*((fullWindows d (g++[y]++[z]):ℝ) - (fullWindows d (g++[y]):ℝ)) -
    residual T b d t (g++[y])
  let v := fun z => pendingLog T b d t y z - (exp t-1)*startMean T b d y
  have hu : (∑ z ∈ I, P y z * exp (u z)) ≤ 1 := by
    unfold u
    induction g using List.reverseRecOn with
    | nil =>
      simp only [List.nil_append,List.cons_append,fullWindows,residual,pending,
        Nat.cast_zero,sub_zero,mul_zero,exp_zero,mul_one]
      exact (transitionKernel_row_sum r.size r.pos r.strict (mem_Icc.mp hy).1
        (mem_Icc.mp hy).2).le
    | append_singleton g x _ =>
      have hx := hg x (by simp)
      rw [List.append_assoc]
      simp only [List.cons_append,List.nil_append,fullWindows_snoc,Nat.cast_add,
        add_sub_cancel_left,residual,pending_snoc]
      exact r.close_window d hx hy ht
  have hv : (∑ z ∈ I, P y z * exp (v z)) ≤ 1 := r.open_window d hy ht
  calc
    _ ≤ ∑ z ∈ I, (P y z * exp (u z) + P y z * exp (v z))/2 := by
      apply sum_le_sum
      intro z _
      have he : energy T b d t (g++[y]++[z]) - energy T b d t (g++[y]) =
          (u z+v z)/2 := by
        have hres : residual T b d t (g++[y]++[z]) = pendingLog T b d t y z := by
          rw [List.append_assoc]
          simp only [List.cons_append,List.nil_append,residual,pending_snoc]
        unfold energy u v
        rw [hres,List.dropLast_concat,List.dropLast_concat,List.map_append,
          List.sum_append,List.map_singleton,List.sum_singleton]
        ring
      rw [he,← mul_add,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (exp_avg _ _) (r.pnn hy z)
    _ ≤ _ := by rw [← sum_div,sum_add_distrib]; linarith

end
end RulerScaling
#print axioms RulerScaling.Regular.energy_step
