import Probability.Circuits.AllLayers

noncomputable section
open PartialTrees FullLayer
namespace AllLayers

def scaled (K t : ℕ) := if t = 0 then ratio K else
  ((K*(K+1)/2 : ℕ):ℝ) * ((M K t).det / (t:ℝ)) / slots K

variable {K t : ℕ}

theorem scaled_eq (hK : 2 ≤ K) (ht : t ≤ K) (b U m : ℕ) [NeZero m]
    (hm : m = K*(K+1)/2+t) :
    ((K*(K+1)/2 : ℕ):ℝ) * cycles hK t b U m = scaled K t := by
  unfold scaled
  split
  · rename_i h
    subst t
    rw [Nat.add_zero] at hm
    have e := single_cycle_ratio hK b U m hm
    change cycles hK 0 b U m = ratio K / (m:ℝ) at e
    rw [e,← hm,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m))]
  · rw [eq_div_iff (slots_pos K).ne',mul_assoc,partial_ratio hK ht b U m hm (by omega)]

lemma scaled_one (hK : 2 ≤ K) : scaled K 1 = ratio K := by
  simp only [scaled,one_ne_zero,↓reduceIte,Nat.cast_one,div_one]
  rw [normalizer hK 1 0,mul_div_cancel_left₀ _ (slots_pos K).ne']

lemma scaled_step (ht : 2 ≤ t) (hk : t ≤ K) :
    scaled K t = scaled K (t-1) * multiplier K t := by
  rw [scaled,scaled,if_neg (by omega),if_neg (by omega),step_ratio ht hk]
  ring

lemma before (hK : 2 ≤ K) (ht : 2*t ≤ K+1) : ratio K ≤ scaled K t := by
  induction t with
  | zero => simp [scaled]
  | succ n ih =>
    by_cases hn : n = 0
    · subst n; rw [scaled_one hK]
    have e := monotone_before (show 2 ≤ n+1 by omega) (show n+1 ≤ K by omega) (by omega)
    rw [Nat.add_sub_cancel] at e
    refine (ih (by omega)).trans ?_
    rw [scaled,scaled,if_neg hn,if_neg (by omega)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e (by positivity)) (slots_pos K).le

def correction (K : ℕ) : ℝ := if K % 2 = 0 then (K:ℝ)/(K+2) else 1

theorem mirror (hK : 2 ≤ K) (ht : K ≤ 2*t) (hk : t < K) :
    scaled K t = scaled K (K-t) * correction K * (1+1/(t:ℝ)) := by
  induction t with
  | zero => omega
  | succ n ih =>
    have pos : 0 < ((n+1:ℕ):ℝ) := by positivity
    by_cases mid : K = 2*(n+1)
    · rw [show K-(n+1) = n+1 by omega,correction,if_pos (by omega)]
      have e : (K:ℝ) = 2 * ((n+1:ℕ):ℝ) := by exact_mod_cast mid
      rw [e]
      field_simp
      ring
    by_cases odd : K+1 = 2*(n+1)
    · rw [correction,if_neg (by omega),show K-(n+1) = n by omega,
        scaled_step (show 2 ≤ n+1 by omega) (show n+1 ≤ K by omega)]
      simp only [multiplier,if_neg (show ¬ n+1 < K+1-(n+1) by omega),
        if_pos (show n+1 = K+1-(n+1) by omega),Nat.add_sub_cancel,mul_one]
    have u := ih (by omega) (by omega)
    have v := scaled_step (show 2 ≤ K-n by omega) (show K-n ≤ K by omega)
    rw [scaled_step (show 2 ≤ n+1 by omega) (show n+1 ≤ K by omega),Nat.add_sub_cancel,u,v]
    have hp : 0 < ((K-n:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
    have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [multiplier,if_pos (show K-n < K+1-(K-n) by omega),
      if_neg (show ¬ n+1 < K+1-(n+1) by omega),if_neg (show ¬ n+1 = K+1-(n+1) by omega)]
    rw [show K+1-(K-n) = n+1 by omega,show K+1-(n+1) = K-n by omega,
      show K-n-1 = K-(n+1) by omega]
    push_cast
    field_simp
    ring

#print axioms mirror

theorem last_layer (hK : 2 ≤ K) :
    scaled K K = ratio K * correction K := by
  have e := mirror (t := K-1) hK (by omega) (by omega)
  rw [show K-(K-1) = 1 by omega,scaled_one hK] at e
  rw [scaled_step hK le_rfl,e]
  have hk : 0 < (K : ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < K by omega))
  have h : 0 < (K:ℝ) := by linarith
  simp only [multiplier,show K+1-K = 1 by omega, if_neg (show ¬K < 1 by omega),
    if_neg (show ¬K=1 by omega),Nat.cast_one,Nat.cast_sub (show 1 ≤ K by omega)]
  field_simp
  ring

theorem lower (hK : 2 ≤ K) (hk : t ≤ K) :
    ratio K * correction K ≤ scaled K t := by
  have hp := ratio_ge_one K
  have hc : 0 ≤ correction K := by unfold correction; split <;> positivity
  by_cases eq : t = K
  · subst t; rw [last_layer hK]
  by_cases h : 2*t ≤ K+1
  · apply le_trans _ (before hK h)
    apply mul_le_of_le_one_right (by linarith)
    unfold correction
    split
    · rw [div_le_one (by positivity)]
      linarith
    · exact le_rfl
  rw [mirror hK (by omega) (by omega)]
  have e := before (t:=K-t) hK (by omega)
  apply le_trans (mul_le_mul_of_nonneg_right e hc)
  apply le_mul_of_one_le_right (mul_nonneg (by linarith) hc)
  exact le_add_of_nonneg_right (by positivity)

theorem sharp_uniform (hK : 2 ≤ K) (ht : t ≤ K) (b U m : ℕ) [NeZero m]
    (hm : m = K*(K+1)/2+t) :
    3/4 ≤ ((K*(K+1)/2 : ℕ):ℝ) * cycles hK t b U m := by
  rw [scaled_eq hK ht b U m hm]
  refine le_trans ?_ (lower hK ht)
  have h : (2:ℝ) ≤ K := by exact_mod_cast hK
  unfold ratio correction
  split
  · have hp : 0 < (K:ℝ) := by linarith
    field_simp
    rw [le_div_iff₀ (by positivity)]
    linarith
  · norm_num

#print axioms last_layer
#print axioms sharp_uniform
end AllLayers
