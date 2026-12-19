import Diameter.Sublinear.SublinearVisits
import Foundations.Saturation

noncomputable section
namespace Sublinear.Settings
open Finset RulerWindowTV Saturation Greedy
variable (s : Settings) {m : ℕ}

def gaps (w : Fin m → s.Letter) := List.ofFn (fun j => (w j).val)

lemma gaps_pos (w : Fin m → s.Letter) : ∀ d ∈ s.gaps w, 0 < d := by
  intro d hd
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hd
  exact (mem_Icc.mp (s.index (w j))).1

lemma run_adj (i : s.Letter) (w : Fin m → s.Letter)
    (hw : markovRunFrom s.chain i m w ≠ 0) :
    AdjSumGe (s.K+1) (i.val :: s.gaps w) := by
  induction m generalizing i with
  | zero => simp [gaps,AdjSumGe]
  | succ m ih =>
    rw [markovRunFrom] at hw
    have h := (s.support i (w 0)).mp (lt_of_le_of_ne ((s.P_prob i).nonneg _)
      (left_ne_zero_of_mul hw).symm)
    have ht := ih (w 0) (Fin.tail w) (right_ne_zero_of_mul hw)
    rw [gaps,List.ofFn_succ]
    exact ⟨h,ht⟩

theorem path_adj (w : Fin m → s.Letter) (hw : markovPathDist s.chain m w ≠ 0) :
    AdjSumGe (s.K+1) (s.gaps w) := by
  cases m with
  | zero => simp [gaps,AdjSumGe]
  | succ m =>
    rw [markovPathDist] at hw
    rw [gaps,List.ofFn_succ]
    exact s.run_adj (w 0) (Fin.tail w) (right_ne_zero_of_mul hw)

lemma gaps_count (w : Fin m → s.Letter) (i : s.Letter) :
    (s.gaps w).count i.val = s.visits i w := by
  unfold gaps visits
  rw [List.ofFn_eq_map,List.count_eq_countP,List.countP_eq_length_filter,
    List.filter_map,List.length_map,← List.toFinset_card_of_nodup
      ((List.nodup_finRange m).filter _)]
  congr 1
  ext j
  simp [Function.comp_def,Subtype.ext_iff]

theorem short_exact (w : Fin m → s.Letter) (hw : markovPathDist s.chain m w ≠ 0)
    (i : s.Letter) : (segSums (s.gaps w)).count i.val = s.visits i w := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp (s.index i)
  rw [count_segSums_eq_count_add_multiSegSums,
    (adjSumGe_iff_count_multiSegSums_zero (s.gaps_pos w)).mp (s.path_adj w hw) _ hl hr,
    Nat.add_zero,gaps_count]

end Sublinear.Settings
#print axioms Sublinear.Settings.short_exact
