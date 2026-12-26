import Counting.Complements.MatchSup

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section
open ComplementPairs.Stage.Threshold RulerInterval.Pairs

open Real

def error (Bs : List Board) (s : ℕ) (m : ℝ) :=
  budget Bs * (2/m) + (|m-rate Bs|+s) * (7/√m)

theorem compare (Bs : List Board) (s : ℕ) {m : ℝ} (hm : 1 ≤ m)
    {h : ℕ → ℝ} {a : ℝ} (hh : ∀ j, 0 ≤ h j ∧ h j ≤ 1)
    (ha : HasSum (fun k => h k * poisson m k) a) :
    |law Bs (fun k => h (s+k)) - a| ≤ error Bs s m := by
  have hp : 0 < m := by linarith
  have hl : 0 ≤ a := ha.nonneg (fun i => mul_nonneg (hh i).1 (pois_pos hp i).le)
  have hu : a ≤ 1 := hasSum_le (fun i => mul_le_of_le_one_left (pois_pos hp i).le (hh i).2)
    ha (poisson_sum _)
  let g := fun i => h i - a
  have hg (i) : |g i| ≤ 1 := abs_le.mpr ⟨by unfold g; linarith [(hh i).1],
    by unfold g; linarith [(hh i).2]⟩
  have hs : HasSum (fun k => g k * poisson m k) 0 := by
    simpa [g,sub_mul] using ha.sub ((poisson_sum m).mul_left a)
  let f := fun k => solution m g (s+k)
  let rem := fun k => (m-rate Bs)*f (k+1) - s*f k
  have hd (k : ℕ) : |f (k+1)-f k| ≤ 2/m := by
    unfold f
    rw [← Nat.add_assoc]
    exact solution_diff hp hg hs _
  have hf (k : ℕ) : |f k| ≤ 7/√m := sup_solution hm hg hs _
  have hr (k : ℕ) : |rem k| ≤ (|m-rate Bs|+s)*(7/√m) := by
    unfold rem
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg s : (0:ℝ) ≤ s),add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hf _) (by positivity))
  have he : law Bs (fun k => h (s+k)) - a = law Bs (op (rate Bs) f) + law Bs rem := by
    rw [← law_add,← law_const Bs a,← law_sub]
    congr 1
    funext k
    change g (s+k) = _
    rw [← stein_eq hp g (s+k)]
    simp only [rem,f,op,Nat.cast_add,Nat.add_assoc]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (sum_bound Bs (by positivity) hd) (law_abs Bs hr))

theorem cutoff (Bs : List Board) (s b : ℕ) {m : ℝ} (hm : 1 ≤ m) :
    |law Bs (fun k => if s+k ≤ b then 1 else 0) - ∑ j ∈ range (b+1), poisson m j| ≤
      error Bs s m := by
  apply compare Bs s hm (h:=fun k => if k ≤ b then 1 else 0) (fun j => by dsimp only; split <;> norm_num)
  have hz := hasSum_sum_of_ne_finset_zero (s:=range (b+1))
    (f:=fun k => (if k ≤ b then (1:ℝ) else 0)*poisson m k)
    (fun i hi => by simp [show ¬ i ≤ b by simp at hi; omega])
  have he : (∑ k ∈ range (b+1), (if k ≤ b then (1:ℝ) else 0)*poisson m k) =
      ∑ j ∈ range (b+1), poisson m j := by
    apply sum_congr rfl
    intro k hk
    rw [if_pos (by rw [mem_range] at hk; omega),one_mul]
  rwa [he] at hz

end
end SlotMatch
#print axioms SlotMatch.compare
#print axioms SlotMatch.cutoff
