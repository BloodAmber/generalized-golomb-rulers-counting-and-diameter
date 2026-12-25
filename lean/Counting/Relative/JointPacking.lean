import Counting.Relative.JointCell
import Counting.Relative.JointFinite
import Probability.Euler.ExitBudget

namespace RulerInterval.Relative.Joint
open Finset Greedy Marks RulerGrid Real
variable {K m S : ℕ}

def order (K : ℕ) := 1 + ∑ j ∈ Icc 1 K, 8*K/j

theorem order_bound (K : ℕ) : (order K:ℝ) ≤ 1+8*K*(1+log K) := by
  by_cases hk : 1 ≤ K
  case neg =>
    have : K = 0 := by omega
    subst K
    simp [order]
  have h := LastExit.BalancedDigraph.harmonic_le_one_add_log hk
  rw [LastExit.BalancedDigraph.harmonic] at h
  rw [order,Nat.cast_add,Nat.cast_one,Nat.cast_sum]
  apply add_le_add_left
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (8:ℝ)*K))
  rw [mul_sum,← Nat.Ico_succ_right,← sum_Ico_add' (fun i => ((8*K/i:ℕ):ℝ)) 0 K (c:=1)]
  rw [range_eq_Ico]
  refine sum_le_sum fun j hj => ?_
  simp only [mul_one_div]
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self (8*K) (j+1)

theorem sparse (hk : 0 < K) (hm : m ≤ K^2) (A B : Finset ℕ)
    (ha : A.card ≤ m+1) (hs : ∀ d < K, pairs A d ≤ K)
    (hb : ∀ d ∈ B, K ≤ d ∧ d ≤ m ∧ d ≤ pairs A d) :
    B.card < order K := by
  have hc : ∀ d ∈ B, d/K ∈ Icc 1 K := by
    intro d hd
    obtain ⟨hl,hu,_⟩ := hb d hd
    rw [mem_Icc,Nat.le_div_iff_mul_le hk,one_mul]
    exact ⟨hl, Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hk).mpr (by nlinarith))⟩
  rw [order,add_comm 1,Nat.lt_succ_iff,card_eq_sum_card_fiberwise hc]
  refine sum_le_sum fun j hj => ?_
  let D := B.filter fun d => d/K = j
  have he : ∑ d ∈ range K, (pairs A d:ℝ) ≤ (K:ℝ)^2 := by
    calc
      _ ≤ ∑ _d ∈ range K, (K:ℝ) := sum_le_sum fun d hd => Nat.cast_le.mpr (hs d (mem_range.mp hd))
      _ = _ := by simp [sq]
  have hA : (A.card:ℝ) ≤ (K:ℝ)^2+1 := by exact_mod_cast ha.trans (Nat.succ_le_succ hm)
  have hl : ∑ _d ∈ D, (j:ℝ)*K ≤ ∑ d ∈ D, (pairs A d:ℝ) := by
    refine sum_le_sum fun d hd => ?_
    obtain ⟨hd',he'⟩ := mem_filter.mp hd
    exact_mod_cast (show j*K ≤ pairs A d by
      rw [← he']; exact (Nat.div_mul_le_self d K).trans (hb d hd').2.2)
  rw [sum_const,nsmul_eq_mul] at hl
  have hu := hl.trans (block_bound hk A D j (fun d hd => (mem_filter.mp hd).2))
  have ht : (D.card:ℝ)*j*K ≤ 8*K*K := by
    nlinarith [show 1 ≤ (K:ℝ) by exact_mod_cast hk]
  rw [Nat.le_div_iff_mul_le (show 0 < j from (mem_Icc.mp hj).1)]
  exact_mod_cast (le_of_mul_le_mul_right ht (by positivity : (0:ℝ) < K))

theorem sparse_word (hk : 0 < K) (hm : m ≤ K^2) {g : List ℕ}
    (hg : g ∈ partialWords (64*K) m S) : (bad K m g).card < order K := by
  obtain ⟨hp,hl,hv,_⟩ := (short_words _ _ _ _).mp hg
  have he (d : ℕ) : pairs (marks g) d = (segSums g).count d := by
    rw [pairs,sorted_marks hp,distances]
  apply sparse hk hm (marks g)
  · rw [← Finset.length_sort (s:=marks g) (r:=(· ≤ ·)),← sorted,sorted_marks hp,length_points,hl]
  · intro d hd
    rw [he]
    exact (hv d (by omega)).trans (by unfold lmCap; omega)
  · intro d hd
    obtain ⟨hm',hd'⟩ := mem_filter.mp hd
    obtain ⟨hl',hu⟩ := mem_Icc.mp hm'
    rw [he]
    exact ⟨by omega,hu,of_decide_eq_true hd'⟩

end RulerInterval.Relative.Joint
#print axioms RulerInterval.Relative.Joint.sparse_word
#print axioms RulerInterval.Relative.Joint.order_bound
