import Counting.Relative.EdgeLower
import Counting.Relative.FineSizeCompact

noncomputable section
namespace RulerInterval.Relative.Fine
open Real Filter LMTransfer LMScale Layers Layers.Scale
open scoped Topology
variable {K m n S x : ℕ}

lemma edge_scale (hk : 0 < (K:ℝ)) (hl : 4 ≤ log K) (h : |gapDeficit K m| < 1) :
    (K:ℝ)^2/4 ≤ m ∧ (m:ℝ) ≤ (K:ℝ)^2 := by
  have hp : 0 < log K := by linarith
  have ht : (K:ℝ)*unit 2 K ≤ (K:ℝ)^2/4 := by
    rw [unit,← mul_div_assoc,← sq,div_le_div_iff₀ (by positivity) (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  rw [gapDeficit,abs_lt,lt_div_iff₀ (by unfold unit; positivity),
    div_lt_iff₀ (by unfold unit; positivity)] at h
  constructor <;> linarith

lemma edge_tangent (hk : 0 < (K:ℝ)) (hl : 0 < log K) (hm : 0 < (m:ℝ)) :
    mainTerm 1 K - gapDeficit K m * loss K ≤ leading m := by
  have h := LMScale.log_increment (show 0 < 2*(m:ℝ) by positivity)
    (show 0 < (K:ℝ)^2 by positivity)
  rw [log_pow] at h
  have he : gapDeficit K m * loss K = ((K:ℝ)^2/2-m)*log K := by
    unfold gapDeficit loss unit
    field_simp
    ring
  rw [he,leading,mainTerm]
  push_cast at h
  linarith

lemma edge_power (hk : 0 < (K:ℝ)) (hl : 12000000 ≤ log K) (hm : (m:ℝ) ≤ (K:ℝ)^2) :
    (m:ℝ)^((37:ℝ)/40) / loss K ≤ (log K)⁻¹ := by
  have hp : 0 < log K := by linarith
  have he : LMScale.base K^222 = ((K:ℝ)^2)^((37:ℝ)/40) := by
    rw [rpow_def_of_pos (by positivity),log_pow,LMScale.base,← exp_nat_mul]
    congr 1
    norm_num
    ring
  have hb := base_large K hl
  have hb1 : 1 ≤ LMScale.base K := by nlinarith
  rw [loss,div_div_eq_mul_div,← one_div,div_le_div_iff₀ (by positivity) hp,one_mul,
    mul_assoc,← sq]
  calc
    _ ≤ LMScale.base K^222 * LMScale.base K := mul_le_mul (by rw [he]; exact rpow_le_rpow (by positivity) hm (by norm_num)) hb (sq_nonneg _) (by positivity)
    _ = LMScale.base K^223 := by ring
    _ ≤ LMScale.base K^240 := pow_le_pow_right₀ hb1 (by decide)
    _ = _ := by rw [show 240 = 120*2 by decide,pow_mul,base_pow K (by exact_mod_cast hk)]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.edge_power
#print axioms RulerInterval.Relative.Fine.edge_scale
#print axioms RulerInterval.Relative.Fine.edge_tangent
