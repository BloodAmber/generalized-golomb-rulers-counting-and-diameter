import Diameter.Sublinear.SublinearPhase
import Diameter.Sublinear.SublinearBounded

noncomputable section
namespace Sublinear.Settings
open Finset Real Greedy Saturation
variable (s : Settings) {n d : ℕ}

def ratePair (d : ℕ) (x : Fin 2 → s.Letter) := s.localRate d (x 0) (x 1)

lemma total_last (w : Fin (n+4) → s.Letter) :
    s.total (s.ratePair d) (n+1) w = s.total (s.ratePair d) n (s.prev w) +
      s.localRate d (s.finalLetter (s.prev (s.prev (s.prev w))))
        (s.finalLetter (s.prev (s.prev w))) := by
  rw [total,sum_range_succ,total]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    congr 1
    funext i
    simp only [readWindow,dif_pos (show j+i.val < n+4 by omega),
      dif_pos (show j+i.val < n+3 by omega)]
    rfl
  · unfold ratePair
    simp only [readWindow,dif_pos (show n+(0 : Fin 2).val < n+4 by simp),
      dif_pos (show n+(1 : Fin 2).val < n+4 by simp)]
    rfl

lemma count_last (d : ℕ) (w : Fin (n+1) → s.Letter) :
    ((segSums (s.gaps w)).count d : ℝ) =
    ((segSums (s.gaps (s.prev w))).count d : ℝ) +
      s.hit d (s.gaps (s.prev w)) (s.finalLetter w) := by
  rw [s.gaps_last w,count_append_one _ _ _ (s.gaps_pos _)]
  simp [hit,mem_suffixSumsPlus_iff,apply_ite (Nat.cast : ℕ → ℝ)]

lemma initial_count (hd : 2*s.K < d) (w : Fin 3 → s.Letter) :
    ((segSums (s.gaps w)).count d : ℝ) ≤ 1 := by
  rw [s.count_last]
  have he : (segSums (s.gaps (s.prev w))).count d = 0 := by
    have h0 := (mem_Icc.mp (s.index (w 0))).2
    have h1 := (mem_Icc.mp (s.index (w 1))).2
    change (segSums [(w 0).val,(w 1).val]).count d = 0
    rw [List.count_eq_zero]
    simp [segSums,prefixSums]
    omega
  rw [he]
  unfold hit
  split <;> norm_num

theorem phase_count (hd : 2*s.K < d) {u : ℝ} (hu : 0 ≤ u)
    (w : Fin (n+3) → s.Letter) :
    u * (((segSums (s.gaps w)).count d : ℝ) - 1) -
      (exp u-1)*s.total (s.ratePair d) n w ≤
    s.phase d u (n+1) w + s.phase d u n (s.prev w) := by
  induction n with
  | zero =>
    simp only [total,range_zero,sum_empty,mul_zero,sub_zero,phase,add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hu (sub_nonpos.mpr (s.initial_count hd w))
  | succ n ih =>
    have h := ih (s.prev w)
    rw [s.count_last d w,s.total_last,phase,increment]
    rw [s.gaps_last (s.prev w)] at h ⊢
    linarith

end Sublinear.Settings
#print axioms Sublinear.Settings.phase_count
#print axioms Sublinear.Settings.total_last
#print axioms Sublinear.Settings.initial_count
