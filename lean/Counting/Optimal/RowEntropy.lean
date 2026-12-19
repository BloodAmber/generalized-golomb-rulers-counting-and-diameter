import Counting.Optimal.Reflection
import Counting.Optimal.BlockCredit

noncomputable section
open Classical Finset TourFiber Greedy LMGraph Real RulerEntropy
namespace LMScale

def logRows (K : ℕ) := ∑ i : Fin K, log ((i.val+1).factorial : ℝ)
def refRows (K : ℕ) := log (cost (greedyPrefix lmCap (K+1)))

lemma source_formula {K t : ℕ} (hK : 2 ≤ K) (ht : t ≤ K) (b U m : ℕ) [NeZero m] :
    log (ways ((graph hK t b U).network m).src : ℝ) = logRows K + log (t.factorial : ℝ) := by
  let N := (graph hK t b U).network m
  have he (v : Vertex K t) : Nat.card {o // N.src o = v} = count v := out_degree hK ht b U v
  change log (ways N.src : ℝ) = _
  rw [ways, Nat.cast_prod, log_prod _ _ (fun _ _ => by positivity)]
  simp_rw [he]
  by_cases hz : t = 0
  · subst t
    have h1 (v : Vertex K 0) : count v = v.val + 1 := by
      have hv := v.isLt
      simp only [↓reduceIte,add_zero] at hv
      unfold count num
      rw [if_pos (by omega)]
    simp_rw [h1]
    simp [logRows, Vertex]
  · let e : Vertex K t ≃ Fin (K+1) := finCongr (by simp [hz])
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_castSucc]
    have h1 (i : Fin K) : count (e.symm i.castSucc) = i.val+1 := by
      have hv : (e.symm i.castSucc).val = i.val := by simp [e]
      unfold count num
      rw [hv,if_pos (by omega)]
    have h2 : count (e.symm (Fin.last K)) = t := by
      have hv : (e.symm (Fin.last K)).val = K := by simp [e]
      unfold count num
      rw [hv,if_neg (by omega)]
    simp_rw [h1,h2]
    rfl

lemma cost_more (l : List ℕ) (t d : ℕ) :
    log (cost (l ++ List.replicate t d)) = log (cost l) + t*log ((d : ℝ)+1) := by
  have h : cost (l ++ List.replicate t d) = cost l * ((d:ℝ)+1)^t := by
    simp [RulerEntropy.cost]
  rw [h, log_mul (cost_pos _).ne' (by positivity),log_pow]

lemma ref_step (K : ℕ) :
    refRows (K+1) = refRows K + ((K:ℝ)+1) * log (K+3 : ℝ) := by
  unfold refRows
  rw [greedyPrefix, cost_more]
  norm_num [lmCap,add_assoc]

lemma ref_formula (K t : ℕ) :
    log (denom K t) = log ((K:ℝ)+1) + refRows K + t*log ((K:ℝ)+3) := by
  rw [denom,log_mul (by positivity) (cost_pos _).ne',greedyList,cost_more]
  norm_num [refRows,add_assoc]

lemma rows_diff (K : ℕ) :
    refRows K - logRows K ≤ (K : ℝ)*(K+1)/2 + 2*K := by
  induction K with
  | zero => norm_num [refRows, logRows, greedyPrefix, lmCap, RulerEntropy.cost]
  | succ n ih =>
    have he : logRows (n+1) = logRows n + log ((n+1).factorial : ℝ) := by
      unfold logRows
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [ref_step,he]
    have h := log_le_sub_one_of_pos (show (0:ℝ) < (n+3 : ℝ)/(n+1) by positivity)
    rw [log_div (by positivity) (by positivity)] at h
    have hx := mul_le_mul_of_nonneg_left h (show 0 ≤ (n:ℝ)+1 by positivity)
    have hc : ((n:ℝ)+1)*((n+3 : ℝ)/(n+1)) = (n:ℝ)+3 := by field_simp
    have h1 := raw_lower (n+1)
    push_cast at h1 ⊢
    linarith

#print axioms source_formula
#print axioms rows_diff

lemma ref_over_rows {K t : ℕ} (hK : 2 ≤ K) (ht : t ≤ K) (b U m : ℕ) [NeZero m]
    (hm : m = K*(K+1)/2+t) :
    log (denom K t) - log (ways ((graph hK t b U).network m).src : ℝ) ≤
      (m : ℝ) + 4*K + 3 := by
  have h := Real.pow_div_factorial_le_exp (x:=(K:ℝ)+3) (by positivity) t
  have h1 := log_le_log (by positivity) h
  rw [log_div (by positivity) (by positivity), log_pow,log_exp] at h1
  have hn : 2*m = K*(K+1)+2*t := by
    rw [hm, ← cap_lmCap_eq, Nat.mul_add,two_mul_cap_lmCap]
  have hm' : 2*(m:ℝ) = (K:ℝ)*(K+1)+2*t := by exact_mod_cast hn
  rw [source_formula hK ht, ref_formula]
  linarith [rows_diff K,log_le_sub_one_of_pos (show 0 < (K:ℝ)+1 by positivity),
    Nat.cast_nonneg (α:=ℝ) t]

#print axioms ref_over_rows
end LMScale
