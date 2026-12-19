import Probability.Pairs.PairDensity
import Probability.Pairs.PairIndex

noncomputable section
namespace RulerInterval.Pairs
open Real Filter Finset Topology RulerMixing RulerWindowTV Rounding
variable {K : ℕ}

abbrev PairWord (K : ℕ) := Fin 2 → Fin (K+1)

def frequency (g : List ℕ) (w : PairWord K) :=
  (hits (w 0) g (w 1):ℝ) / ((g.length-1:ℕ):ℝ)

/-- Positive deficits on the finite support of the comparison distribution. -/
def deficit (q : PairWord K → ℝ) (g : List ℕ) :=
  ∑ w, max (q w - frequency g w) 0

lemma split_pairs (F : PairWord K → ℝ) :
    ∑ w, F w = ∑ y, ∑ z, F ![y,z] := by
  rw [split_words]
  apply sum_congr rfl
  intro y _
  rw [split_words]
  apply sum_congr rfl
  intro z _
  rw [Fintype.sum_unique]
  congr 1

lemma count_le (g : List ℕ) :
    ∑ w : PairWord K, (hits (w 0) g (w 1):ℝ) ≤ ((g.length-1:ℕ):ℝ) := by
  induction g with
  | nil => simp [hits]
  | cons x g ih =>
    by_cases hg : g = []
    · simp [hg,hits,starts]
    have hl := List.length_pos_iff.mpr hg
    let T := univ.filter fun w : PairWord K => starts (w 0) g ∧ x = (w 1).val+1
    have hc : T.card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨ha,hx⟩ := (mem_filter.mp ha).2
      obtain ⟨hb,hy⟩ := (mem_filter.mp hb).2
      funext i
      fin_cases i
      · exact Fin.ext (Nat.add_right_cancel (Option.some.inj (ha.symm.trans hb)))
      · exact Fin.ext (Nat.add_right_cancel (hx.symm.trans hy))
    have ht : (∑ w : PairWord K, if starts (w 0) g ∧ x = (w 1).val+1 then (1:ℝ) else 0) ≤ 1 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast hc
    simp only [hits,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_add_distrib,
      List.length_cons,Nat.add_sub_cancel]
    rw [Nat.cast_sub hl,Nat.cast_one] at ih
    linarith

lemma mass_le_one (g : List ℕ) : ∑ w : PairWord K, frequency g w ≤ 1 := by
  unfold frequency
  rw [← sum_div]
  by_cases h : g.length-1 = 0
  · simp [h]
  exact (div_le_one (by positivity)).mpr (count_le g)

theorem deficit_eq (q : PairWord K → ℝ) (hq : IsProb q) (g : List ℕ) :
    deficit q g = ((∑ w, |q w - frequency g w|) +
      (1 - ∑ w : PairWord K, frequency g w))/2 := by
  have h (x : ℝ) : max x 0 = (|x| + x)/2 := by
    rcases le_total 0 x with h|h
    · rw [max_eq_left h,abs_of_nonneg h]; ring
    · rw [max_eq_right h,abs_of_nonpos h]; ring
  simp only [deficit,h,← sum_div,sum_add_distrib,sum_sub_distrib,hq.sum_eq_one]

lemma rounded_deficit (K : ℕ) (g : List ℕ) :
    |deficit (target K 2) g - deficit (discrete K 2) g| ≤ 24/((K:ℝ)+1) := by
  rw [deficit,deficit,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have ht := rounded_tv K 2
  unfold tv at ht
  norm_num at ht
  apply le_trans (b:=∑ w, |discrete K 2 w - target K 2 w|)
  · apply sum_le_sum
    intro w _
    simp only [max_def]
    split_ifs <;> rw [abs_le] <;>
        constructor <;> linarith [le_abs_self (discrete K 2 w - target K 2 w),
          neg_le_abs (discrete K 2 w - target K 2 w)]
  · rw [show 24/((K:ℝ)+1) = 2*(12/((K:ℝ)+1)) by ring]
    linarith

end RulerInterval.Pairs
#print axioms RulerInterval.Pairs.mass_le_one
#print axioms RulerInterval.Pairs.deficit_eq
#print axioms RulerInterval.Pairs.rounded_deficit
