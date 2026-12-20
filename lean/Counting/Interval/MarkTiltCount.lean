import Counting.Interval.MarkTiltLocal

noncomputable section
namespace RulerInterval.MarkTilt
open Finset Real Soft
variable {a t : ℝ} {n x y K : ℕ}

open Greedy Filter Layers.Scale
open scoped Topology
variable {c u : ℝ}

open Layers
variable {m : ℕ → ℕ} {d : ℝ}

theorem fixed_marks (hd : 0 < d)
    (hm : Tendsto (fun n => gapDeficit (layer 1 n) (m n)) atTop (𝓝 d)) :
    Tendsto (fun n => (log (Layers.slice n (m n)).card - mainTerm 1 (layer 1 n)) /
      size (layer 1 n)) atTop (𝓝 (2*√(π^2/6)*√d-d)) := by
  suffices h : Tendsto (fun n => level n (m n)) atTop (𝓝 (2*√(π^2/6)*√d-d)) by
    apply h.congr'
    filter_upwards [local_positive hd hm] with n hn
    simp only [level,hn.2,size]
  apply tendsto_order.2
  refine ⟨fun t ht => local_lower hd hm ht,?_⟩
  intro t ht
  let c := √(π^2/6)/√d
  have hp : 0 < π^2/6 := by positivity
  have hc : 0 < c := by unfold c; positivity
  have h1 : π^2/6/c = √(π^2/6)*√d := by
    unfold c
    rw [div_div_eq_mul_div,div_eq_iff (by positivity)]
    linarith [congrArg (fun z : ℝ => z*√d) (Real.sq_sqrt hp.le)]
  have h2 : c*d = √(π^2/6)*√d := by
    unfold c
    rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
    linarith [congrArg (fun z : ℝ => √(π^2/6)*z) (Real.sq_sqrt hd.le)]
  exact local_upper hd hm hc (by linarith)

theorem point_probability (hd : 0 < d)
    (hm : Tendsto (fun n => gapDeficit (layer 1 n) (m n)) atTop (𝓝 d)) :
    Tendsto (fun n => log (((Layers.slice n (m n)).card:ℝ)/(sets n lmCap).card) /
      size (layer 1 n)) atTop (𝓝 (-rateFn d)) := by
  have h := (fixed_marks hd hm).sub third_limit
  have he : 2*√(π^2/6)*√d-d-π^2/6 = -rateFn d := by
    rw [rateFn,sub_sq,Real.sq_sqrt hd.le,Real.sq_sqrt (by positivity)]
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards [local_positive hd hm] with n hn
  have hp : 0 < (Layers.slice n (m n)).card := lt_trans Nat.zero_lt_one hn.1
  have hq : 0 < (sets n lmCap).card := hp.trans_le (card_le_card (filter_subset _ _))
  rw [log_div (by positivity) (by positivity)]
  unfold normalized size
  ring

end RulerInterval.MarkTilt
#print axioms RulerInterval.MarkTilt.fixed_marks
#print axioms RulerInterval.MarkTilt.point_probability
