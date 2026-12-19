import Diameter.SublinearBounds.SublinearLongTail
import Diameter.SublinearBounds.SublinearRateScale

noncomputable section
namespace Sublinear.Settings
open Finset Real Greedy RulerWindowTV
variable (s : Settings) {n d gap N : ℕ} {u η B t : ℝ}

def longCut (d n gap N : ℕ) (η t : ℝ) :=
  s.weightedCutoff (s.rateScale * (s.rateCoeff d * s.K / s.Z)) n gap N η t

theorem long_finite (hk : 100 ≤ s.K) (hd : 2*s.K < d) (hu : 0 ≤ u) (f : ℕ → ℕ)
    (hN : 0 < N) (he : 0 < η) (hg : 40*log s.K ≤ (gap:ℝ))
    (hB : s.longCut d n gap N η t ≤ s.rateScale * B) :
    ∑ w ∈ univ.filter (fun w : Fin (n+3) → s.Letter =>
      f d < (segSums (s.gaps w)).count d), markovPathDist s.chain (n+3) w ≤
      exp (((exp u-1)*B - u*(f d))/2) +
        N * (((2+gap:ℕ):ℝ)*exp (-(log (1+η)*t/((2+gap:ℕ):ℝ)))) := by
  have hx := s.bounded_tail (s.scaledPair d)
    (fun x => mul_nonneg s.rateScale_pos.le (s.local_range d (x 0) (x 1)).1)
    (fun x => (s.local_range d (x 0) (x 1)).2) hN he
    (by omega : n+2 ≤ n+3+1) (by omega : 0 < 2+gap) hg t
  have h := add_le_add (s.long_joint hd hu f B n) hx
  rw [← sum_union_inter] at h
  have hn := (isProb_markovPathDist s.chain (n+3)).nonneg
  refine le_trans ?_ ((le_add_of_nonneg_right (sum_nonneg (fun w _ => hn w))).trans h)
  apply sum_le_sum_of_subset_of_nonneg _ (fun w _ _ => hn w)
  intro w hw
  by_cases hb : s.total (s.ratePair d) n w ≤ B
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2,hb⟩)
  refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
  have hs : s.total (s.scaledPair d) n w = s.rateScale * s.total (s.ratePair d) n w := by
    simp only [total,scaledPair,mul_sum]
  rw [hs]
  refine le_trans ?_ (hB.trans (mul_le_mul_of_nonneg_left (le_of_not_ge hb) s.rateScale_pos.le))
  unfold longCut weightedCutoff
  gcongr
  exact s.scaled_mean hk d

end Sublinear.Settings
#print axioms Sublinear.Settings.long_finite
