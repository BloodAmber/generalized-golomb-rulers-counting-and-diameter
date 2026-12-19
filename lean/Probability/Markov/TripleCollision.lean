import Probability.Markov.RoundedTV

noncomputable section
namespace Rounding
open Finset RulerMixing RulerWindowTV
variable {K : ℕ}

lemma transition_square (i : Fin (K+1)) :
    ∑ j, ((refChain K).trans i j)^2 = 1/(refDeg K i:ℝ) := by
  calc
    _ = ∑ j, (refChain K).trans i j * (1/(refDeg K i:ℝ)) := by
      apply sum_congr rfl
      intro j _
      change (refTrans K i j)^2 = refTrans K i j * _
      unfold refTrans
      split <;> simp [sq]
    _ = _ := by rw [← sum_mul,((refChain K).trans_prob i).sum_eq_one,one_mul]

theorem triple_collision (K : ℕ) :
    ∑ w, (discrete K 3 w)^2 = ((K:ℝ)+1)/(refTotalDeg K:ℝ)^2 := by
  rw [split_words]
  simp_rw [split_words (n:=1),split_words (n:=0)]
  simp only [Fintype.sum_unique,discrete,markovPathFromDist,markovRunFrom,
    Fin.cons_zero,Fin.tail_cons,mul_one]
  rw [sum_comm]
  have h (y : Fin (K+1)) :
      ∑ x, ∑ z, (refStationary K x * ((refChain K).trans x y *
        (refChain K).trans y z))^2 = 1/(refTotalDeg K:ℝ)^2 := by
    simp_rw [← mul_assoc,refChain_detailed_balance K _ y,mul_pow,
      ← mul_sum,transition_square,← sum_mul,← mul_sum,transition_square]
    unfold refStationary
    have hp := Nat.cast_pos (α:=ℝ) |>.mpr (refDeg_pos K y)
    have ht := Nat.cast_pos (α:=ℝ) |>.mpr (refTotalDeg_pos K)
    field_simp
    ring
  simp_rw [h]
  simp [div_eq_mul_inv]

lemma sparse_triples {C : ℝ} (hc : 0 ≤ C)
    (T : Finset (Fin 3 → Fin (K+1))) (ht : (T.card:ℝ) ≤ C*((K:ℝ)+1)^2) :
    (∑ w ∈ T, discrete K 3 w)^2 ≤ 4*C/((K:ℝ)+1) := by
  have h := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (discrete K 3)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  have hs : ∑ w ∈ T, (discrete K 3 w)^2 ≤ ∑ w, (discrete K 3 w)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [triple_collision] at hs
  refine h.trans ((mul_le_mul ht hs (by positivity) (by positivity)).trans ?_)
  have hz : ((K:ℝ)+1)^2 ≤ 2*(refTotalDeg K:ℝ) := by exact_mod_cast total_lower K
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (refTotalDeg_pos K)
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hz 2) hc
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end Rounding
#print axioms Rounding.sparse_triples
#print axioms Rounding.triple_collision
