import Counting.LowerBounds.BlendMean

noncomputable section
namespace RulerInterval.Blend
open Finset Real
variable {k r i j d : ℕ}

open Superlinear Greedy Adjacency
local notation "D" => letters k r
variable {g : List ℕ} {c : ℝ}

def Within (k r : ℕ) (c : ℝ) (g : List ℕ) :=
  ∀ x ∈ letters k r, (g.count x:ℝ) ≤ c * mass k r x

lemma budget (hg : ∀ x ∈ g, x ∈ D) (hw : Within k r c g)
    (f : ℕ → ℝ) (hf : ∀ x ∈ D, 0 ≤ f x) :
    (g.map f).sum ≤ c * ∑ x ∈ D, mass k r x * f x := by
  unfold letters
  rw [by_count g hg, mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hw x hx) (hf x hx)

lemma single_le (hg : ∀ x ∈ g, x ∈ D) (hw : Within k r c g) (d : ℕ) :
    (g.count d:ℝ) ≤ c * single k r d := by
  by_cases hd : d ∈ D
  · rw [single,if_pos hd]
    exact hw _ hd
  simp [single,hd,List.count_eq_zero_of_not_mem (show d ∉ g from fun e => hd (hg d e))]

lemma short_budget (h : Size k r) (hd : d < 2*(k+1)) (hc : 0 ≤ c)
    (hg : ∀ x ∈ g, x ∈ D) (hw : Within k r c g) :
    (g.map (startMean k r d)).sum ≤ c*((d:ℝ)-single k r d) := by
  apply (budget hg hw (startMean k r d) (fun _ hx => start_nn h d hx)).trans
  rw [mean_eq h]
  apply mul_le_mul_of_nonneg_left _ hc
  linarith [short_capacity h hd]

theorem short_tail (h : Size k r) (hi : i ∈ D) (hd : k < d) (hu : d < 2*(k+1))
    {η : ℝ} (hc : 0 < c) (he : 0 < η)
    (S : List (List ℕ)) (nd : S.Nodup)
    (hg : ∀ g ∈ S, ∀ x ∈ g, x ∈ D)
    (n : ℕ) (depth : ∀ g ∈ S, g.length = n)
    (adj : ∀ g ∈ S, AdjOk (k+1) g)
    (cap : ∀ g ∈ S, Within k r c g)
    (bad : ∀ g ∈ S, (1+η)*c*d+1 < ((segSums g).count d:ℝ)) :
    (S.map (walk k r i)).sum ≤ exp (-(((1+η)*log (1+η)-η)*(c*k)/2)) := by
  have hp : 0 < (k:ℝ) := (positive h hi).trans_le (mass_bounds h hi).2.2
  have hv : 0 < c*d := mul_pos hc (Nat.cast_pos.mpr (by omega))
  have hh : c*((d:ℝ)-single k r d) ≤ c*d := by
    have hn : 0 ≤ single k r d := by
      unfold single
      split
      · exact (positive h ‹_›).le
      exact le_rfl
    nlinarith
  apply le_trans (window_budget h hi d hv he hh S nd hg n depth
    (fun g h' => short_budget h hu hc.le (hg _ h') (cap g h')) ?_)
  · rw [exp_le_exp]
    have hx : 0 ≤ (1+η)*log (1+η)-η := by linarith [log_rate he.le]
    linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd.le)
      (mul_nonneg hx hc.le)]
  intro g h'
  have ht : ((segSums g).count d:ℝ) ≤ (g.count d:ℝ) + fullWindows d g + 1 := by
    exact_mod_cast hit_bound g (adj g h') hu
  linarith [bad g h',single_le (hg g h') (cap g h') d]

end RulerInterval.Blend
#print axioms RulerInterval.Blend.short_tail
