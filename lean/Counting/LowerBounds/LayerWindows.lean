import Counting.LowerBounds.LayerDistances

open Finset Real Superlinear RulerConcentration
namespace RulerInterval.Layers
noncomputable section

def lastMean (D : Finset ℕ) (Q : ℕ → ℕ → ℝ) (d x y : ℕ) :=
  ∑ z ∈ D, Q y z * (score d [x,y,z]:ℝ)

def startMean (D : Finset ℕ) (Q : ℕ → ℕ → ℝ) (d x : ℕ) :=
  ∑ y ∈ D, Q x y * lastMean D Q d x y

def pendingLog (D : Finset ℕ) (Q : ℕ → ℕ → ℝ) (d : ℕ) (t : ℝ) (x y : ℕ) :=
  log (1+(exp t-1)*lastMean D Q d x y)

variable {t : ℝ}
variable {k s L : ℕ} {B : Finset ℕ} {w : ℕ → ℝ}
local notation "I" => Icc L (k+s)
local notation "P" => kernel I B w

lemma last_nn (h : Profile k s L B w) (d x : ℕ) {y : ℕ} (hy : y ∈ I) :
    0 ≤ lastMean I P d x y :=
  sum_nonneg fun z _ => mul_nonneg (h.nn hy z) (Nat.cast_nonneg _)

lemma start_nn (h : Profile k s L B w) (d : ℕ) {x : ℕ} (_hx : x ∈ I) :
    0 ≤ startMean I P d x :=
  sum_nonneg fun y hy => mul_nonneg (h.nn _hx y) (last_nn h d x hy)

lemma pending_nn (h : Profile k s L B w) (d x : ℕ) {y : ℕ} (hy : y ∈ I) (ht : 0 ≤ t) :
    0 ≤ pendingLog I P d t x y :=
  log_nonneg (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (one_le_exp ht))
    (last_nn h d x hy)))

theorem close_window (h : Profile k s L B w) (d : ℕ) {x y : ℕ} (hx : x ∈ I)
    (hy : y ∈ I) (ht : 0 ≤ t) :
    (∑ z ∈ I, P y z * exp (t*(score d [x,y,z]:ℝ) - pendingLog I P d t x y)) ≤ 1 := by
  simp only [exp_sub,← mul_div_assoc,← sum_div]
  rw [div_le_iff₀ (exp_pos _),one_mul,pendingLog,exp_log (by
    have := mul_nonneg (sub_nonneg.mpr (one_le_exp ht)) (last_nn h d x hy)
    linarith)]
  calc
    _ ≤ ∑ z ∈ I, (P y z + (exp t-1)*(P y z * (score d [x,y,z]:ℝ))) := by
      apply sum_le_sum
      intro z hz
      have hscore : (score d [x,y,z]:ℝ) ≤ 1 := by
        exact_mod_cast score_le_one d [x,y,z] (by
          have := h.low
          simp only [List.mem_cons,List.not_mem_nil,or_false]
          rintro i (rfl|rfl|rfl) <;> simp only [mem_Icc] at * <;> omega)
      linarith [mul_le_mul_of_nonneg_left
        (exp_mul_le_linear_unit (Nat.cast_nonneg _) hscore t) (h.nn hy z)]
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,h.stochastic hy,lastMean]

theorem open_window (h : Profile k s L B w) (d : ℕ) {y : ℕ} (hy : y ∈ I) (ht : 0 ≤ t) :
    (∑ z ∈ I, P y z * exp (pendingLog I P d t y z - (exp t-1)*startMean I P d y)) ≤ 1 := by
  simp only [exp_sub,← mul_div_assoc,← sum_div]
  rw [div_le_iff₀ (exp_pos _),one_mul]
  calc
    _ = ∑ z ∈ I, (P y z + (exp t-1)*(P y z * lastMean I P d y z)) := by
      apply sum_congr rfl
      intro z hz
      rw [pendingLog,exp_log (by
        have := mul_nonneg (sub_nonneg.mpr (one_le_exp ht)) (last_nn h d y hz)
        linarith)]
      ring
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,h.stochastic hy,startMean,add_comm]
      exact add_one_le_exp _

def residual (D : Finset ℕ) (Q : ℕ → ℕ → ℝ) (d : ℕ) (t : ℝ) (g : List ℕ) :=
  match pending g with
  | none => 0
  | some (x,y) => pendingLog D Q d t x y

def energy (D : Finset ℕ) (Q : ℕ → ℕ → ℝ) (d : ℕ) (t : ℝ) (g : List ℕ) :=
  (t*(fullWindows d g:ℝ) + residual D Q d t g -
    (exp t-1)*(g.dropLast.map (startMean D Q d)).sum)/2



lemma residual_nn (h : Profile k s L B w) (d : ℕ) (ht : 0 ≤ t)
    (g : List ℕ) (hg : ∀ i ∈ g, i ∈ I) : 0 ≤ residual I P d t g := by
  induction g using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton g y _ =>
    induction g using List.reverseRecOn with
    | nil => exact le_rfl
    | append_singleton g x _ =>
      have hy := hg y (by simp)
      rw [List.append_assoc]
      simp only [List.cons_append,List.nil_append,residual,pending_snoc]
      exact pending_nn h d x hy ht

theorem energy_step (h : Profile k s L B w) (d : ℕ) (ht : 0 ≤ t)
    (g : List ℕ) (y : ℕ) (hg : ∀ i ∈ g++[y], i ∈ I) :
    (∑ z ∈ I, P y z * exp (energy I P d t (g++[y]++[z]) -
      energy I P d t (g++[y]))) ≤ 1 := by
  have hy := hg y (by simp)
  let u := fun z => t*((fullWindows d (g++[y]++[z]):ℝ) - (fullWindows d (g++[y]):ℝ)) -
    residual I P d t (g++[y])
  let v := fun z => pendingLog I P d t y z - (exp t-1)*startMean I P d y
  have hu : (∑ z ∈ I, P y z * exp (u z)) ≤ 1 := by
    unfold u
    induction g using List.reverseRecOn with
    | nil =>
      simp only [List.nil_append,List.cons_append,fullWindows,residual,pending,
        Nat.cast_zero,sub_zero,mul_zero,exp_zero,mul_one]
      exact (h.stochastic hy).le
    | append_singleton g x _ =>
      have hx := hg x (by simp)
      rw [List.append_assoc]
      simp only [List.cons_append,List.nil_append,fullWindows_snoc,Nat.cast_add,
        add_sub_cancel_left,residual,pending_snoc]
      exact close_window h d hx hy ht
  have hv : (∑ z ∈ I, P y z * exp (v z)) ≤ 1 := open_window h d hy ht
  calc
    _ ≤ ∑ z ∈ I, (P y z * exp (u z) + P y z * exp (v z))/2 := by
      apply sum_le_sum
      intro z _
      have he : energy I P d t (g++[y]++[z]) - energy I P d t (g++[y]) =
          (u z+v z)/2 := by
        have hres : residual I P d t (g++[y]++[z]) = pendingLog I P d t y z := by
          rw [List.append_assoc]
          simp only [List.cons_append,List.nil_append,residual,pending_snoc]
        unfold energy u v
        rw [hres,List.dropLast_concat,List.dropLast_concat,List.map_append,
          List.sum_append,List.map_singleton,List.sum_singleton]
        ring
      rw [he,← mul_add,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (RulerScaling.exp_avg _ _) (h.nn hy z)
    _ ≤ _ := by rw [← sum_div,sum_add_distrib]; linarith

end
end RulerInterval.Layers
#print axioms RulerInterval.Layers.energy_step
