import Probability.Pairs.PairInside
noncomputable section
namespace RulerInterval.Pairs
open Finset Classical Rounding
variable {K : ℕ}

lemma restricted_gap (K : ℕ) (A : Finset ℕ) (S : Set Actual) :
    eventGap K A (inside K S) = ∑ w : PairWord K,
      (target K 2 w-frequency (revWord A) w)*testSet S (raw w) := by
  rw [eventGap,roundedMean,inside_empirical]
  simp only [sub_mul,sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro w _
  have hr : raw w ∈ Set.range (raw (K:=K)) := ⟨w,rfl⟩
  change _ * testSet (inside K S) (raw w) = _
  simp [testSet,inside,hr,Set.indicator]

lemma event_bound (K : ℕ) (A : Finset ℕ) (S : Set Actual) :
    eventGap K A S ≤ pairTV K A := by
  have hm : windowTest (testSet (inside K S)) A ≤ windowTest (testSet S) A := by
    apply window_mono (by decide)
    intro v
    by_cases h : v ∈ inside K S
    · simp [testSet,h,h.1]
    rw [testSet,Set.indicator_of_not_mem h]
    exact (test_range S v).1
  have he : roundedMean K (testSet S) = roundedMean K (testSet (inside K S)) := by
    apply sum_congr rfl
    intro w _
    have hr : raw w ∈ Set.range (raw (K:=K)) := ⟨w,rfl⟩
    change _ * testSet S (raw w) = _ * testSet (inside K S) (raw w)
    simp [testSet,inside,hr,Set.indicator]
  apply le_trans (b:=eventGap K A (inside K S))
  · unfold eventGap
    rw [he]
    exact sub_le_sub_left hm _
  rw [restricted_gap,pairTV,deficit]
  apply sum_le_sum
  intro w _
  by_cases h : raw w ∈ S
  · rw [testSet,Set.indicator_of_mem h,mul_one]
    exact le_max_left _ _
  rw [testSet,Set.indicator_of_not_mem h,mul_zero]
  exact le_max_right _ _

theorem pair_full_tv (K : ℕ) (A : Finset ℕ) : fullTV K 2 A = pairTV K A := by
  apply le_antisymm
  · apply ciSup_le
    intro S
    rw [abs_le]
    exact ⟨by linarith [event_bound K A Sᶜ,gap_compl (by decide : 1 ≤ 2) K A S],
      event_bound K A S⟩
  let D := fun w : PairWord K => target K 2 w-frequency (revWord A) w
  let S := raw '' {w : PairWord K | 0 ≤ D w}
  have he : pairTV K A = eventGap K A (inside K S) := by
    rw [restricted_gap,pairTV,deficit]
    apply sum_congr rfl
    intro w _
    have hm : raw w ∈ S ↔ 0 ≤ D w := (raw_injective K).mem_set_image
    change max (D w) 0 = D w*testSet S (raw w)
    by_cases h : 0 ≤ D w
    · rw [max_eq_left h,testSet,Set.indicator_of_mem (hm.mpr h),mul_one]
    rw [max_eq_right (le_of_not_ge h),testSet,Set.indicator_of_not_mem (mt hm.mp h),mul_zero]
  exact he.le.trans ((le_abs_self _).trans (event_le_tv (by decide) _ _ _))

end RulerInterval.Pairs
#print axioms RulerInterval.Pairs.pair_full_tv
