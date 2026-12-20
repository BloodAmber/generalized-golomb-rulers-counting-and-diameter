import Counting.LowerBounds.LayerMean
import Counting.LowerBounds.LayerLongTail

noncomputable section
namespace RulerInterval.Layers
open Finset Greedy Adjacency Saturation Blend
variable {I : Finset ℕ} {k s a x y z : ℕ} {g : List ℕ}
variable {B : Finset ℕ} {w : ℕ → ℝ} {L : ℕ}
local notation "J" => Icc L (k+s)
local notation "E" => edgeMix B w
local notation "P" => kernel J B w
local notation "M" => degree J B w
open Shannon Real RulerScaling WordMass
variable {i : ℕ} {W : ℕ → List ℕ → ℝ} {t : ℝ}

open Superlinear
lemma single_le {c : ℝ} (hg : ∀ x ∈ g, x ∈ J) (hw : ∀ j ∈ J, (g.count j:ℝ) ≤ c*M j) (d : ℕ) :
    (g.count d:ℝ) ≤ c * singles J E d := by
  by_cases hd : d ∈ J
  · rw [singles,if_pos hd]
    exact hw _ hd
  simp [singles,hd,List.count_eq_zero_of_not_mem (show d ∉ g from fun e => hd (hg d e))]

theorem Profile.short_tail {c : ℝ} (h : Profile k s L B w) (hw : Law J P W) (hi : i ∈ J) (hd : k < d) (hu : d < 2*(k+1))
    {η : ℝ} (hc : 0 < c) (he : 0 < η)
    (S : List (List ℕ)) (nd : S.Nodup)
    (hg : ∀ g ∈ S, ∀ x ∈ g, x ∈ J)
    (n : ℕ) (depth : ∀ g ∈ S, g.length = n)
    (adj : ∀ g ∈ S, AdjOk (k+1) g)
    (cap : ∀ g ∈ S, ∀ j ∈ J, (g.count j:ℝ) ≤ c*M j)
    (bad : ∀ g ∈ S, (1+η)*c*d+1 < ((segSums g).count d:ℝ)) :
    (S.map (W i)).sum ≤ exp (-(((1+η)*log (1+η)-η)*(c*k)/2)) := by
  have hv : 0 < c*d := mul_pos hc (Nat.cast_pos.mpr (by omega))
  have hh : c*((d:ℝ)-singles J E d) ≤ c*d := by
    have hn : 0 ≤ singles J E d := by
      unfold singles
      split
      · exact (h.mass ‹_›).1.le
      exact le_rfl
    nlinarith
  apply le_trans (window_budget h hw hi d hv he hh S nd hg n depth
    (fun g h' => h.short_budget hc.le (hg _ h') (cap g h') d) ?_)
  · rw [exp_le_exp]
    have hx : 0 ≤ (1+η)*log (1+η)-η := by linarith [log_rate he.le]
    linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd.le)
      (mul_nonneg hx hc.le)]
  intro g h'
  have ht : ((segSums g).count d:ℝ) ≤ (g.count d:ℝ) + fullWindows d g + 1 := by
    exact_mod_cast hit_bound g (adj g h') hu
  linarith [bad g h',single_le (hg g h') (cap g h') d]


theorem Profile.distance_tail {c η : ℝ} (h : Profile k s L B w) (hw : Law J P W)
    (hi : i ∈ J) (ha : k < a) (hc : 1/2 ≤ c) (he : 0 < η)
    (S : List (List ℕ)) (nd : S.Nodup)
    (hg : ∀ g ∈ S, ∀ x ∈ g, x ∈ J)
    (n : ℕ) (depth : ∀ g ∈ S, g.length = n)
    (adj : ∀ g ∈ S, AdjOk (k+1) g)
    (cap : ∀ g ∈ S, ∀ j ∈ J, (g.count j:ℝ) ≤ c*M j)
    (prior : ∀ g ∈ S, ∀ j ∈ Ioc k a, j < a → (segSums g).count j ≤ 2*j)
    (bad : ∀ g ∈ S, (1+η)*c*(min a (4*k):ℕ)+1 < ((segSums g).count a:ℝ)) :
    (S.map (W i)).sum ≤ exp (-(((1+η)*log (1+η)-η)*(c*k)/2)) := by
  have hp : 0 < c := by linarith
  by_cases hu : a < 2*(k+1)
  · rw [min_eq_left (by have := h.pos; omega : a ≤ 4*k)] at bad
    exact h.short_tail hw hi ha hu hp he S nd hg n depth adj cap bad
  have ht : 0 < log (1+η) := log_pos (by linarith)
  have hb (g) (hh : g ∈ S) (j) (hj : j ∈ Ioc k (k+6*s)) : (segSums g).count j ≤ 2*j := by
    have := h.narrow
    rw [mem_Ioc] at hj
    exact prior g hh j (mem_Ioc.mpr ⟨hj.1,by omega⟩) (by omega)
  apply le_trans (h.long_tail hw hi hc (by omega : 2*k+2 ≤ a) ht.le S nd hg n depth
    adj cap hb (u:=(1+η)*c*(min a (4*k):ℕ)) (fun g hh => by linarith [bad g hh]))
  rw [exp_log (by positivity),exp_le_exp]
  have hx : 0 ≤ (1+η)*log (1+η)-η := by linarith [log_rate he.le]
  have hh := mul_nonneg hx hp.le
  linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show k ≤ min a (4*k) by omega)) hh,
    mul_nonneg hh (Nat.cast_nonneg (α:=ℝ) k)]

end RulerInterval.Layers
#print axioms RulerInterval.Layers.Profile.distance_tail
#print axioms RulerInterval.Layers.Profile.short_tail
