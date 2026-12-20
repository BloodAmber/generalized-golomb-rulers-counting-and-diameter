import Counting.LowerBounds.DeletionPoint

noncomputable section
namespace RulerInterval.Deletion
open Finset Real Filter
open scoped Topology
variable {A B : Finset ℕ} {x d n : ℕ} {f g : ℕ → ℕ}

open Layers.Scale
variable {K : ℕ} {ε : ℝ}

open Greedy
variable {m : ℕ → ℕ} {y : ℝ}

open MarkTilt

theorem eventual_fixed (hf : Near f) (hy : 0 < y)
    (hm : Tendsto (fun n => gapDeficit (layer 1 n) (m n)) atTop (𝓝 y)) :
    ∀ᶠ n in atTop, 0 < (fixed n f (m n)).card := by
  filter_upwards [local_positive hy (plus_limit near_lm hf hm)] with n hn
  exact slice_pos (f:=lmCap) (lt_trans Nat.zero_lt_one hn.1)

theorem universal_fixed (hf : Near f) (hy : 0 < y)
    (hm : Tendsto (fun n => gapDeficit (layer 1 n) (m n)) atTop (𝓝 y)) :
    Tendsto (fun n => localRate n f (m n)) atTop (𝓝 (2*√(π^2/6)*√y-y)) := by
  have hp := plus_limit near_lm hf hm
  have hl := (fixed_marks hy hp).sub ((distance_limit near_lm hf).const_mul 4)
  have hu := (fixed_marks hy (minus_limit hf near_lm hm)).add ((distance_limit hf near_lm).const_mul 4)
  rw [mul_zero,sub_zero] at hl
  rw [mul_zero,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [local_positive hy hp,log_slice lmCap f] with n hn hh
    exact sub_le_iff_le_add.mpr (hh (m n) (lt_trans Nat.zero_lt_one hn.1))
  · filter_upwards [eventual_fixed hf hy hm,enough hf near_lm hm,log_slice f lmCap]
      with n hn he hh
    specialize hh (m n-distance f lmCap n)
    rw [Nat.sub_add_cancel he] at hh
    exact hh hn

theorem universal_point
    (hf : Tendsto (fun i : ℕ => ((f i:ℝ)-i)*(log i)^2/i) atTop (𝓝 0))
    (hy : 0 < y)
    (hm : Tendsto (fun n => gapDeficit (layer 1 n) (m n)) atTop (𝓝 y)) :
    Tendsto (fun n => log (((fixed n f (m n)).card:ℝ)/(sets n f).card) /
      size (layer 1 n)) atTop (𝓝 (-(√y-√(π^2/6))^2)) := by
  have h := (universal_fixed hf hy hm).sub (universal hf)
  have he : 2*√(π^2/6)*√y-y-π^2/6 = -(√y-√(π^2/6))^2 := by
    rw [sub_sq,Real.sq_sqrt hy.le,Real.sq_sqrt (by positivity)]
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventual_fixed hf hy hm] with n hn
  rw [log_div (by positivity) (positive_count n f).ne']
  unfold remainder localRate size
  ring

end RulerInterval.Deletion
#print axioms RulerInterval.Deletion.eventual_fixed
#print axioms RulerInterval.Deletion.universal_fixed
#print axioms RulerInterval.Deletion.universal_point
