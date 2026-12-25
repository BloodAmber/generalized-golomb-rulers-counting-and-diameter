import Counting.Complements.RunMass

namespace ComplementPairs.Stage
open Finset
noncomputable section

def weighted (R B : ℕ) (f : ℕ → ℝ) := ∑ r ∈ range (B+1), (runs R B r:ℝ)*f r

def highMean (R B : ℕ) (f : ℕ → ℝ) :=
  weighted R B f / (R+B-1).choose B

lemma weighted_step (R B : ℕ) (f : ℕ → ℝ) :
    (B+1:ℝ)*weighted R (B+1) f =
    weighted R B (fun r => (B+(r:ℝ))*f r + (R-(r:ℝ))*f (r+1)) := by
  unfold weighted
  rw [sum_range_succ',mul_add,mul_sum]
  have h0 : runs R (B+1) 0 = 0 := by simp [runs]
  simp only [h0,Nat.cast_zero,zero_mul,mul_zero,add_zero]
  let g := fun r : ℕ => ((B:ℝ)+r)*runs R B r * f r
  have shift : ∑ r ∈ range (B+1), g (r+1) = ∑ r ∈ range (B+1), g r := by
    have hz : g 0 = 0 := by cases B <;> simp [g,runs]
    have ht : g (B+1) = 0 := by
      have h : runs R B (B+1) = 0 := by
        by_contra hh
        have := (runs_support hh).2
        omega
      simp [g,h]
    have h := sum_range_succ' g (B+1)
    rw [sum_range_succ,ht,hz] at h
    exact (add_right_cancel h).symm
  calc
    _ = ∑ r ∈ range (B+1), (g (r+1) + (R-(r:ℝ))*runs R B r*f (r+1)) := by
      apply sum_congr rfl
      intro r _
      have h := congrArg (Nat.cast (R:=ℝ)) (runs_step R B r)
      push_cast at h
      have he : (((R-r:ℕ):ℝ))*runs R B r = ((R:ℝ)-r)*runs R B r := by
        by_cases hh : runs R B r = 0
        · simp [hh]
        rw [Nat.cast_sub (runs_support hh).1]
      rw [he] at h
      unfold g
      push_cast
      linear_combination f (r+1) * h
    _ = _ := by
      rw [sum_add_distrib,shift,← sum_add_distrib]
      apply sum_congr rfl
      intro r _
      unfold g
      ring

lemma high_step {R B : ℕ} (hd : 0 < R+B) (f : ℕ → ℝ) :
    highMean R (B+1) f = highMean R B
      (fun r => ((B+(r:ℝ))*f r + (R-(r:ℝ))*f (r+1)) / (R+B:ℝ)) := by
  have h := Nat.succ_mul_choose_eq (R+B-1) B
  rw [show (R+B-1).succ = R+B by omega] at h
  have he := congrArg (Nat.cast (R:=ℝ)) h
  push_cast at he
  unfold highMean
  rw [show R+(B+1)-1 = R+B by omega]
  have hu (g : ℕ → ℝ) : weighted R B (fun r => g r / (R+B:ℝ)) =
      weighted R B g / (R+B:ℝ) := by
    simp only [weighted,Finset.sum_div,mul_div_assoc]
  rw [hu,div_div,he,← weighted_step]
  rw [mul_comm (B+1:ℝ),mul_div_mul_right _ _ (by positivity : (B:ℝ)+1 ≠ 0)]

lemma high_congr {R B : ℕ} {f g : ℕ → ℝ}
    (h : ∀ r, r ≤ R → r ≤ B → f r = g r) : highMean R B f = highMean R B g := by
  unfold highMean weighted
  congr 1
  apply sum_congr rfl
  intro r _
  by_cases hh : runs R B r = 0
  · simp [hh]
  rw [h _ (runs_support hh).1 (runs_support hh).2]

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.weighted_step
#print axioms ComplementPairs.Stage.high_step
#print axioms ComplementPairs.Stage.high_congr
