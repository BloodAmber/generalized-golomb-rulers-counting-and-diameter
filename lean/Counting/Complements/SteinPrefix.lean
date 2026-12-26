import Probability.Pairs.PairLaw
import Counting.Complements.StableVariance
namespace ComplementPairs.Stage.Threshold
open Polynomial Adjacency Finset Greedy Real RulerInterval.Pairs
noncomputable section
variable {m : ℝ} {h : ℕ → ℝ}

lemma pois_step (m : ℝ) (k : ℕ) :
    (↑(k+1:ℕ):ℝ) * poisson m (k+1) = m * poisson m k := by
  unfold poisson
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
  field_simp
  ring

lemma centered_sum (m : ℝ) : HasSum (fun k : ℕ => (m-k)*poisson m k) 0 := by
  have hm : HasSum (fun k : ℕ => (k:ℝ)*poisson m k) m := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [pois_step]
    simpa using (poisson_sum m).mul_left m
  simpa [sub_mul] using ((poisson_sum m).mul_left m).sub hm

lemma partial_center (m : ℝ) (n : ℕ) :
    ∑ k ∈ range n, (m-k)*poisson m k = n * poisson m n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,pois_step]; ring

lemma prefix_sign {g : ℕ → ℝ} (hs : HasSum g 0) (n : ℕ)
    (hg : ∀ k : ℕ, n ≤ k → 0 ≤ g k) : ∑ k ∈ range n, g k ≤ 0 := by
  exact sum_le_hasSum (range n) (fun k hk => hg k (by simp at hk; omega)) hs

lemma prefix_bound (hm : 0 < m) (hc : ∀ i, |h i| ≤ 1)
    (hs : HasSum (fun k => h k * poisson m k) 0) (n : ℕ) :
    |(m-n)*(∑ k ∈ range n, h k * poisson m k)| ≤ n * poisson m n := by
  suffices aux : ∀ f : ℕ → ℝ, (∀ i, |f i| ≤ 1) → HasSum (fun k => f k * poisson m k) 0 →
      (m-n)*(∑ k ∈ range n, f k * poisson m k) ≤ n * poisson m n by
    refine abs_le.mpr ⟨?_,aux h hc hs⟩
    have hx := aux (fun k => -h k) (by simpa using hc) (by simpa using hs.neg)
    simp only [neg_mul,sum_neg_distrib,mul_neg] at hx
    linarith
  intro f hf ht
  let g := fun k : ℕ => (m-n)*(f k * poisson m k) - (m-k)*poisson m k
  have hg : HasSum g 0 := by simpa [g] using (ht.mul_left (m-n)).sub (centered_sum m)
  rw [← partial_center,← sub_nonpos, mul_sum,← sum_sub_distrib]
  rcases le_total (n:ℝ) m with ha|ha
  · apply sum_nonpos
    intro k hk
    have hk' : (k:ℝ) ≤ n := by exact_mod_cast (mem_range.mp hk).le
    rw [← mul_assoc,← sub_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [(abs_le.mp (hf k)).2])
      (by unfold poisson; positivity)
  · apply prefix_sign hg
    intro k hk
    have hk' : (n:ℝ) ≤ k := by exact_mod_cast hk
    unfold g
    rw [← mul_assoc,← sub_mul]
    exact mul_nonneg (by nlinarith [(abs_le.mp (hf k)).2]) (by unfold poisson; positivity)

def solution (m : ℝ) (h : ℕ → ℝ) (n : ℕ) :=
  (∑ k ∈ range n, h k * poisson m k) / (n * poisson m n)

lemma pois_pos (hm : 0 < m) (n : ℕ) : 0 < poisson m n := by
  unfold poisson; positivity

lemma stein_eq (hm : 0 < m) (h : ℕ → ℝ) (n : ℕ) :
    m * solution m h (n+1) - n * solution m h n = h n := by
  have hp := pois_pos hm n
  unfold solution
  rw [sum_range_succ,pois_step]
  cases n with
  | zero => simp; field_simp; ring
  | succ n => field_simp; ring

lemma solution_diff (hm : 0 < m) (hc : ∀ i, |h i| ≤ 1)
    (hs : HasSum (fun k => h k * poisson m k) 0) (n : ℕ) :
    |solution m h (n+1) - solution m h n| ≤ 2/m := by
  have hh : |(m-n)*solution m h n| ≤ 1 := by
    by_cases hn : n = 0
    · simp [hn,solution]
    have hp := pois_pos hm n
    rw [solution,← mul_div_assoc,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)*poisson m n),
      div_le_iff₀ (by positivity),one_mul]
    exact prefix_bound hm hc hs n
  rw [le_div_iff₀ hm,← show |solution m h (n+1) - solution m h n| * |m| = |solution m h (n+1) - solution m h n| * m by rw [abs_of_pos hm],← abs_mul,show
    (solution m h (n+1)-solution m h n)*m = h n - (m-n)*solution m h n by
      linear_combination stein_eq hm h n]
  exact (abs_sub _ _).trans (by linarith [hc n])

end
end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.solution_diff
