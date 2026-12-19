import Probability.Circuits.LayerMirror
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open PartialTrees FullLayer
namespace AllLayers
variable {K t : ℕ}

lemma initial_range (hK : 2 ≤ K) :
    0 < (K:ℝ) ∧ 1 ≤ ratio K ∧ ratio K ≤ 3/2 ∧ ratio K ≤ 1+1/(K:ℝ) := by
  have h : (2:ℝ) ≤ K := by exact_mod_cast hK
  have p : 0 < (K:ℝ) := by linarith
  have u : 1/(K:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h
  have v : 0 < 1/(K:ℝ) := by positivity
  refine ⟨p,ratio_ge_one _,?_⟩
  unfold ratio
  split <;> constructor <;> linarith

lemma early_step (ht : 2 ≤ t) (h : 2*t ≤ K) :
    scaled K t = scaled K (t-1) * (1 + 1/((t:ℝ)*((K+1-t:ℕ):ℝ))) := by
  rw [scaled_step ht (by omega)]
  simp only [multiplier,if_pos (show t < K+1-t by omega)]

lemma early (hK : 2 ≤ K) (ht : 1 ≤ t) (h : 2*t ≤ K) :
    scaled K t ≤ ratio K * (2*t/(t+1:ℝ)) ∧
    scaled K t ≤ ratio K + 6 * Real.log t / K := by
  obtain ⟨kp,rp,ru,_⟩ := initial_range hK
  induction t with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · subst n; rw [scaled_one hK]; norm_num
    obtain ⟨a,b⟩ := ih (by omega) (by omega)
    have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    have sn : 0 < scaled K n := lt_of_lt_of_le (by linarith) (before hK (by omega))
    have small : scaled K n ≤ 3 := by
      apply a.trans
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith
    let l : ℝ := ((K+1-(n+1):ℕ):ℝ)
    have hl : (n:ℝ)+2 ≤ l := by unfold l; exact_mod_cast (show n+2 ≤ K+1-(n+1) by omega)
    have hk : (K:ℝ) ≤ 2*l := by unfold l; exact_mod_cast (show K ≤ 2*(K+1-(n+1)) by omega)
    have lp : 0 < l := by linarith
    rw [early_step (by omega) h, Nat.add_sub_cancel, Nat.cast_add,Nat.cast_one]
    constructor
    · calc
        _ ≤ ratio K * (2*n/(n+1:ℝ)) * (1 + 1 / (((n:ℝ)+1) * (n+2))) := by
          apply mul_le_mul a _ (by positivity) (by linarith)
          exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left hl (by positivity)))
        _ ≤ _ := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          field_simp
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
    · have lg : 1 / ((n:ℝ)+1) ≤ Real.log ((n:ℝ)+1) - Real.log n := by
        have q := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
        rw [Real.log_div np.ne' (by positivity)] at q
        have v : (n:ℝ)/(n+1) + 1/((n:ℝ)+1) = 1 := by field_simp
        linarith
      have delta : scaled K n * (1 / (((n:ℝ)+1)*l)) ≤ 6 * (1 / ((n:ℝ)+1)) / K := by
        field_simp
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right (show scaled K n * (K:ℝ) ≤ 6*l by nlinarith) (show 0 ≤ (n:ℝ)+1 by positivity)]
      have f := mul_le_mul_of_nonneg_left lg (by positivity : (0:ℝ) ≤ 6)
      have g := div_le_div_of_nonneg_right f kp.le
      rw [mul_sub,sub_div] at g
      rw [mul_add,mul_one]
      unfold l at delta
      linarith

#print axioms early

lemma early_bounds (hK : 2 ≤ K) (ht : 2*t ≤ K) :
    0 ≤ scaled K t ∧ scaled K t ≤ 3 ∧ scaled K t ≤ 1+(1+6*Real.log K)/K := by
  obtain ⟨kp,rp,ru,rq⟩ := initial_range hK
  have lg := Real.log_nonneg (show 1 ≤ (K:ℝ) by exact_mod_cast (show 1 ≤ K by omega))
  refine ⟨le_trans (by linarith : 0 ≤ ratio K) (before hK (by omega)),?_⟩
  rw [add_div]
  by_cases ht0 : t = 0
  · subst t; simp only [scaled,↓reduceIte]
    constructor <;> linarith [show 0 ≤ 6*Real.log K/K by positivity]
  obtain ⟨a,b⟩ := early hK (show 1 ≤ t by omega) ht
  constructor
  · apply a.trans
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  · have h := Real.log_le_log (by positivity : 0 < (t:ℝ))
      (show (t:ℝ) ≤ K by exact_mod_cast (show t ≤ K by omega))
    have e := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 6)) kp.le
    linarith

theorem scaled_bounds (hK : 2 ≤ K) (ht : t ≤ K) :
    1-1/(K:ℝ) ≤ scaled K t ∧ scaled K t ≤ 6 ∧ scaled K t ≤ 1+(7+6*Real.log K)/K := by
  have k : (2:ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨kp,rp,ru,rq⟩ := initial_range hK
  have hc : correction K ≤ 1 := by
    unfold correction; split
    · rw [div_le_one (by positivity)]; linarith
    · exact le_rfl
  have lo : 1-1/(K:ℝ) ≤ ratio K * correction K := by
    unfold ratio correction
    split
    · field_simp
      first | nlinarith | (rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
    · linarith [show (0:ℝ) < 1/K by positivity]
  refine ⟨lo.trans (lower hK ht),?_⟩
  have lg := Real.log_nonneg (show 1 ≤ (K:ℝ) by linarith)
  have eq : (7+6*Real.log K)/K = (1+6*Real.log K)/K+6/K := by ring
  rw [eq]
  by_cases he : 2*t ≤ K
  · obtain ⟨_,a,b⟩ := early_bounds hK he
    constructor <;> linarith [show (0:ℝ) < 6/K by positivity]
  by_cases hend : t = K
  · subst t; rw [last_layer hK]
    have le := mul_le_of_le_one_right (by linarith : 0 ≤ ratio K) hc
    have h1 : 1/(K:ℝ) ≤ (1+6*Real.log K)/K :=
      div_le_div_of_nonneg_right (by linarith) kp.le
    constructor <;> linarith [show (0:ℝ) < 6/K by positivity]
  rw [mirror hK (by omega) (by omega)]
  obtain ⟨p,a,b⟩ := early_bounds (t:=K-t) hK (by omega)
  have u := mul_le_of_le_one_right p hc
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  have tx : (K:ℝ) ≤ 2*t := by exact_mod_cast (show K ≤ 2*t by omega)
  have e : scaled K (K-t) * correction K * (1/(t:ℝ)) ≤ 6/K := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ tp kp]
    nlinarith
  have d : 6/(K:ℝ) ≤ 3 := by rw [div_le_iff₀ kp]; linarith
  rw [mul_add,mul_one]
  constructor <;> linarith

#print axioms scaled_bounds

/-- Explicit uniform relative error for the actual experiment, including
partial layers and with no regularity assumptions on the pairing. -/
theorem relative_error (hK : 2 ≤ K) (ht : t ≤ K) (b U m : ℕ) [NeZero m]
    (hm : m = K*(K+1)/2+t) :
    |(m:ℝ) * cycles hK t b U m - 1| ≤ (19 + 6 * Real.log K) / K := by
  let p := cycles hK t b U m
  let s := K*(K+1)/2
  have pp : 0 ≤ p := by unfold p cycles; dsimp; positivity
  have k : (2:ℝ) ≤ K := by exact_mod_cast hK
  have kp : 0 < (K:ℝ) := by linarith
  have lg := Real.log_nonneg (show 1 ≤ (K:ℝ) by linarith)
  obtain ⟨a,c,d⟩ := scaled_bounds hK ht
  have eq : (s:ℝ)*p = scaled K t := scaled_eq hK ht b U m hm
  rw [← eq] at a c d
  have hkt : (K:ℝ)*t ≤ 2*s := by
    have e : K*t ≤ 2*s := by
      have u := Nat.mul_le_mul_left K ht
      unfold s
      rw [Nat.mul_add,Nat.mul_one]
      omega
    exact_mod_cast e
  have u : (t:ℝ)*p ≤ 12/K := by
    rw [le_div_iff₀ kp]
    nlinarith [mul_le_mul_of_nonneg_right hkt pp]
  have h : (m:ℝ) = s+(t:ℝ) := by exact_mod_cast hm
  change |(m:ℝ)*p-1| ≤ _
  rw [h,add_mul,abs_le]
  have l : 1/(K:ℝ) ≤ (19+6*Real.log K)/K :=
    div_le_div_of_nonneg_right (by linarith) kp.le
  have v : (19+6*Real.log K)/K = (7+6*Real.log K)/K + 12/K := by ring
  constructor <;> linarith [show 0 ≤ (t:ℝ)*p by positivity]

#print axioms relative_error
end AllLayers
