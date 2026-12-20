import Counting.Interval.CriticalCharge

noncomputable section
namespace RulerInterval.Critical
open Finset Real Filter Layers.Scale Deletion MarkTilt Soft
open scoped Topology
variable {f : ℕ → ℕ} {r s c a t β : ℝ} {K n x : ℕ}

structure Control (f : ℕ → ℕ) (r : ℝ) (K : ℕ) : Prop where
  low : ∀ i < threshold K, (f i:ℝ) ≤ 3*unit 2 K
  mid : ∀ i ≥ threshold K, i ≤ K → (f i:ℝ) ≤ factor r K*i
  high : ∀ i ≥ K, (f i:ℝ) ≤ factor |r| K*i
  cut : (threshold K:ℝ) ≤ unit 2 K
  sign : 0 ≤ factor r K

lemma Profile.control (hf : Profile f s) (hr : s < r) :
    ∀ᶠ K in atTop, Control f r K := by
  filter_upwards [hf.small,hf.band hr,hf.far hr,threshold_bounds,
    (factor_limit r).eventually (lt_mem_nhds zero_lt_one)] with K h1 h2 h3 h4 h5
  exact ⟨h1,h2,h3,h4.2.1,h5.le⟩

lemma Control.cost_bound (h : Control f r K) (hp : 0 < (K:ℝ)) (ha : 0 < a)
    (hb : β = 4*a) (he : β*K = log K + t) (hu : 4 ≤ β*K) (n : ℕ) :
    cost (4*a) (fee a t n) (2*n) n f ≤ β*n +
      (3*(unit 2 K)^2*(β*K+2) + factor r K*(bulk β K + K + K*(halfBasel/β) + 1/a^2)) +
      factor |r| K*(K*(halfBasel/(β-3/K)) + 1/a^2) := by
  have hv : 0 < β-3/K := sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))
  have hx : 0 ≤ unit 2 K := (Nat.cast_nonneg _).trans h.cut
  let F := fun i => (f i:ℝ)*fee a t n i
  let D := fun i : ℕ => if i < threshold K then 3*unit 2 K*(β*K+2) else 0
  have hm (i : ℕ) : 0 ≤ charge a t i :=
    (mul_nonneg (Nat.cast_nonneg _) (nn ha t n i)).trans (major ha t n i)
  have h1 (i) (hi : i ∈ Icc 1 K) : F i ≤ D i + factor r K*charge a t i := by
    unfold D F
    split
    next hil =>
      apply le_add_of_le_of_nonneg _ (mul_nonneg h.sign (hm i))
      exact mul_le_mul (h.low i hil)
        (by rw [hb] at he hu ⊢; exact short_fee ha hp (mem_Icc.mp hi).2 hu he)
        (nn ha t n i) (by positivity)
    next hil =>
      rw [zero_add]
      apply (mul_le_mul_of_nonneg_right (h.mid i (by omega) (mem_Icc.mp hi).2) (nn ha t n i)).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (major ha t n i) h.sign
  have hs : (∑ i ∈ Icc 1 K, D i) ≤ 3*(unit 2 K)^2*(β*K+2) := by
    unfold D
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have ht : ((Icc 1 K).filter fun i => i < threshold K) ⊆ range (threshold K) :=
      fun i hi => mem_range.mpr (mem_filter.mp hi).2
    have hj := card_le_card ht
    rw [card_range] at hj
    linarith only [mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hj).trans h.cut)
      (show 0 ≤ 3*unit 2 K*(β*K+2) from mul_nonneg (by positivity) (by linarith))]
  have h2 := sum_le_sum h1
  rw [sum_add_distrib,← mul_sum] at h2
  have h3 := h2.trans (add_le_add hs (mul_le_mul_of_nonneg_left (bulk_bound hp ha hb he) h.sign))
  have hr : 0 ≤ factor |r| K := by unfold factor; positivity
  have h4 (i) (hi : i ∈ Icc (K+1) (2*n)) : F i ≤ factor |r| K*charge a t i := by
    apply (mul_le_mul_of_nonneg_right (h.high i (by have := (mem_Icc.mp hi).1; omega)) (nn ha t n i)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (major ha t n i) hr
  have h5 := sum_le_sum h4
  rw [← mul_sum] at h5
  have h6 := h5.trans (mul_le_mul_of_nonneg_left (far_bound hp ha hb he hv (2*n)) hr)
  have ht := split_ranges F (fun i => mul_nonneg (Nat.cast_nonneg _) (nn ha t n i)) (2*n) K
  rw [cost,← hb,add_assoc (β*n)]
  exact add_le_add_left (ht.trans (add_le_add h3 h6)) _

end RulerInterval.Critical
#print axioms RulerInterval.Critical.Control.cost_bound
