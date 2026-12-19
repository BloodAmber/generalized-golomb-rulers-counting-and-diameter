import Diameter.Grid.CellLayerLP
noncomputable section
namespace RulerGrid
open Real Finset
variable {K : ℕ} {x p : ℝ}

def deficit (m : ℕ) (x : ℝ) := (1-min 1 (x/m))/m

lemma deficit_nonneg (m : ℕ) (x : ℝ) : 0 ≤ deficit m x :=
  div_nonneg (sub_nonneg.mpr (min_le_left _ _)) (by positivity)

lemma harmonic (hx : 1/2 ≤ x) (K : ℕ) :
    log ((K:ℝ)/(4*x)) ≤ 4*∑ i ∈ range K, deficit (i+1) x := by
  have hx' : 0 < x := by linarith
  induction K with
  | zero => simp
  | succ k ih =>
    by_cases h : ((k+1:ℕ):ℝ) ≤ 4*x
    · exact (log_nonpos (by positivity) ((div_le_one (by positivity)).mpr h)).trans
        (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => deficit_nonneg _ _))
    push_cast at h ⊢
    have hk : 0 < (k:ℝ) := by linarith
    have hl := log_le_sub_one_of_pos (show 0 < ((k:ℝ)+1)/k by positivity)
    rw [log_div (by positivity) hk.ne'] at hl
    have ht : ((k:ℝ)+1)/k-1 ≤ 4*deficit (k+1) x := by
      unfold deficit
      rw [Nat.cast_add,Nat.cast_one,min_eq_right ((div_le_one (by positivity)).mpr (by linarith))]
      have ha : x/((k:ℝ)+1) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      rw [← mul_div_assoc]
      apply le_trans _ (div_le_div_of_nonneg_right
        (show 2 ≤ 4*(1-x/((k:ℝ)+1)) by linarith) (by positivity))
      field_simp
      rw [div_le_div_iff₀ hk (by positivity)]
      linarith
    rw [log_div hk.ne' (by positivity)] at ih
    rw [sum_range_succ,log_div (by positivity) (by positivity)]
    linarith

def meanDeficit (K : ℕ) (x : ℝ) :=
  deficit 1 x/2+(∑ i ∈ range K, deficit (i+1) x)/(2*K:ℝ)

theorem harmonic_cover (hp : 0 < p) (hk : 0 < K) (hk' : 8*p*K ≤ 1)
    (hx : 0 < x) (hmin : 1 ≤ x*K) :
    1-meanDeficit K x ≤ (4*x/K)^p := by
  have hk0 : 0 < (K:ℝ) := by positivity
  have hs : 0 ≤ ∑ i ∈ range K, deficit (i+1) x := sum_nonneg fun _ _ => deficit_nonneg _ _
  have hl := log_le_sub_one_of_pos (rpow_pos_of_pos (show 0 < 4*x/K by positivity) p)
  rw [log_rpow (by positivity),log_div (by positivity) hk0.ne'] at hl
  have he : p*(log K-log (4*x)) ≤ meanDeficit K x := by
    unfold meanDeficit
    by_cases h : 1/2 ≤ x
    · apply le_add_of_nonneg_of_le (div_nonneg (deficit_nonneg _ _) (by norm_num))
      have hh := harmonic h K
      rw [log_div hk0.ne' (by positivity)] at hh
      apply (mul_le_mul_of_nonneg_left hh hp.le).trans
      rw [le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hk' hs]
    apply le_add_of_le_of_nonneg _ (div_nonneg hs (by positivity))
    have hh : (K:ℝ)⁻¹ ≤ 4*x := by
      rw [inv_le_iff_one_le_mul₀ hk0]
      linarith
    have ht := log_le_log (inv_pos.mpr hk0) hh
    rw [log_inv] at ht
    have hb : log K-log (4*x) ≤ 2*K := by linarith [log_le_sub_one_of_pos hk0]
    simp only [deficit,Nat.cast_one,div_one,min_eq_right (show x ≤ 1 by linarith)]
    linarith [mul_le_mul_of_nonneg_left hb hp.le]
  linarith

end RulerGrid
#print axioms RulerGrid.harmonic_cover
