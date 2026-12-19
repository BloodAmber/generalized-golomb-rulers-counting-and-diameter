import Diameter.Scaling.ShortMean
import Probability.Concentration.Concentration
import Diameter.Scaling.LongBudget

open Finset Real Superlinear RulerConcentration
namespace RulerScaling
noncomputable section

def lastMean (T : ℕ) (b : ℕ → ℝ) (d x y : ℕ) :=
  ∑ z ∈ Icc 1 (T-1), transitionKernel T b y z * (score d [x,y,z]:ℝ)

def startMean (T : ℕ) (b : ℕ → ℝ) (d x : ℕ) :=
  ∑ y ∈ Icc 1 (T-1), transitionKernel T b x y * lastMean T b d x y

def pendingLog (T : ℕ) (b : ℕ → ℝ) (d : ℕ) (t : ℝ) (x y : ℕ) :=
  log (1+(exp t-1)*lastMean T b d x y)

variable {T : ℕ} {b : ℕ → ℝ} {t : ℝ}
local notation "I" => Icc 1 (T-1)
local notation "P" => transitionKernel T b

lemma Regular.pnn (r : Regular T b) {y : ℕ} (hy : y ∈ I) (z : ℕ) :
    0 ≤ P y z := transitionKernel_nonneg r.size r.nn r.pos r.strict
      (mem_Icc.mp hy).1 (mem_Icc.mp hy).2 z

lemma Regular.last_nn (r : Regular T b) (d x : ℕ) {y : ℕ} (hy : y ∈ I) :
    0 ≤ lastMean T b d x y :=
  sum_nonneg fun z _ => mul_nonneg (r.pnn hy z) (Nat.cast_nonneg _)

lemma Regular.start_nn (r : Regular T b) (d : ℕ) {x : ℕ} (hx : x ∈ I) :
    0 ≤ startMean T b d x :=
  sum_nonneg fun y hy => mul_nonneg (r.pnn hx y) (r.last_nn d x hy)

lemma Regular.pending_nn (r : Regular T b) (d x : ℕ) {y : ℕ} (hy : y ∈ I) (ht : 0 ≤ t) :
    0 ≤ pendingLog T b d t x y :=
  log_nonneg (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (one_le_exp ht))
    (r.last_nn d x hy)))

theorem Regular.close_window (r : Regular T b) (d : ℕ) {x y : ℕ} (hx : x ∈ I)
    (hy : y ∈ I) (ht : 0 ≤ t) :
    (∑ z ∈ I, P y z * exp (t*(score d [x,y,z]:ℝ) - pendingLog T b d t x y)) ≤ 1 := by
  simp only [exp_sub,← mul_div_assoc,← sum_div]
  rw [div_le_iff₀ (exp_pos _),one_mul,pendingLog,exp_log (by
    have := mul_nonneg (sub_nonneg.mpr (one_le_exp ht)) (r.last_nn d x hy)
    linarith)]
  calc
    _ ≤ ∑ z ∈ I, (P y z + (exp t-1)*(P y z * (score d [x,y,z]:ℝ))) := by
      apply sum_le_sum
      intro z hz
      have h : (score d [x,y,z]:ℝ) ≤ 1 := by
        exact_mod_cast score_le_one d [x,y,z] (by
          simp only [List.mem_cons,List.not_mem_nil,or_false]
          rintro i (rfl|rfl|rfl) <;> simp only [mem_Icc] at * <;> omega)
      linarith [mul_le_mul_of_nonneg_left
        (exp_mul_le_linear_unit (Nat.cast_nonneg _) h t) (r.pnn hy z)]
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,transitionKernel_row_sum r.size r.pos r.strict
        (mem_Icc.mp hy).1 (mem_Icc.mp hy).2,lastMean]

theorem Regular.open_window (r : Regular T b) (d : ℕ) {y : ℕ} (hy : y ∈ I) (ht : 0 ≤ t) :
    (∑ z ∈ I, P y z * exp (pendingLog T b d t y z - (exp t-1)*startMean T b d y)) ≤ 1 := by
  simp only [exp_sub,← mul_div_assoc,← sum_div]
  rw [div_le_iff₀ (exp_pos _),one_mul]
  calc
    _ = ∑ z ∈ I, (P y z + (exp t-1)*(P y z * lastMean T b d y z)) := by
      apply sum_congr rfl
      intro z hz
      rw [pendingLog,exp_log (by
        have := mul_nonneg (sub_nonneg.mpr (one_le_exp ht)) (r.last_nn d y hz)
        linarith)]
      ring
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,transitionKernel_row_sum r.size r.pos r.strict
        (mem_Icc.mp hy).1 (mem_Icc.mp hy).2,startMean,add_comm]
      exact add_one_le_exp _

end
end RulerScaling
#print axioms RulerScaling.Regular.open_window
#print axioms RulerScaling.Regular.close_window
