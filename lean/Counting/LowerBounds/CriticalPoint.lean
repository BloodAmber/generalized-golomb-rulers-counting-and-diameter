import Counting.LowerBounds.CriticalFixed

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers Layers.Scale
open scoped Topology
variable {a b D p r s t : ℝ} {N K n : ℕ} {f : ℕ → ℕ} {q : ℕ → ℝ}
open MarkTilt
variable {d : ℝ} {m : ℕ → ℕ}

open Deletion

theorem point_probability (hf : Tendsto (fun i : ℕ => ((f i:ℝ)-i)*(log i)^2/i) atTop (𝓝 s))
    (hd : 0 < d+s/6)
    (hm : Tendsto (fun n => gapDeficit (layer 1 n) (m n)) atTop (𝓝 d)) :
    Tendsto (fun n => log (((fixed n f (m n)).card:ℝ)/(sets n f).card) /
      size (layer 1 n)) atTop (𝓝 (-(√(d+s/6)-√(π^2/6))^2)) := by
  have hc : Tendsto (value f) atTop (𝓝 (π^2/6+s/6)) := by
    unfold value mainTerm
    simpa using coefficient hf
  have h := (Profile.fixed_limit hf hd hm).sub hc
  have he : 2*√(π^2/6)*√(d+s/6)-d-(π^2/6+s/6) = -(√(d+s/6)-√(π^2/6))^2 := by
    rw [sub_sq,Real.sq_sqrt hd.le,Real.sq_sqrt (by positivity)]
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards [Profile.positive_fixed hf hd hm] with n hn
  rw [log_div (Nat.cast_pos.mpr hn.1).ne' (positive_count n f).ne']
  unfold value localRate size
  ring

end RulerInterval.Critical
#print axioms RulerInterval.Critical.point_probability
