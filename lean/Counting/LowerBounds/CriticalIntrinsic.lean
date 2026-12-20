import Counting.LowerBounds.CriticalMaximum
import Counting.LowerBounds.CriticalLimit

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers Layers.Scale
open scoped Topology
variable {a b D p r s t : ℝ} {N K n : ℕ} {f : ℕ → ℕ} {q : ℕ → ℝ}
open MarkTilt
variable {d : ℝ} {m : ℕ → ℕ}

def lead (M : ℕ) := (M:ℝ)/2*(log (2*M)-1)
def scale (M : ℕ) := 4*(M:ℝ)/log (2*M)
def ratio (K M : ℕ) := 2*(M:ℝ)/(K:ℝ)^2

lemma tangent {M : ℕ} (hk : 0 < (K:ℝ)) (hm : 0 < (M:ℝ)) :
    let u := (M:ℝ)-(K:ℝ)^2/2
    let R := lead M-mainTerm 1 K-u*log K
    0 ≤ R ∧ R ≤ u^2/(K:ℝ)^2 := by
  have hx : 0 < ratio K M := by unfold ratio; positivity
  have he : log (ratio K M) = log (2*M)-2*log K := by
    unfold ratio
    rw [log_div (by positivity) (by positivity),log_pow]
    norm_num
  have h1 := log_le_sub_one_of_pos hx
  have h2 := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv,he] at h2
  rw [he] at h1
  have h3 := mul_le_mul_of_nonneg_left h2 hm.le
  have h4 := mul_le_mul_of_nonneg_left h1 hm.le
  rw [mul_sub,show (M:ℝ)*(ratio K M)⁻¹ = (K:ℝ)^2/2 by unfold ratio; field_simp; ring] at h3
  unfold lead mainTerm
  dsimp only
  constructor
  · linarith only [h3]
  · unfold ratio at h4
    rw [le_div_iff₀ (by positivity)]
    field_simp at h4
    rw [le_div_iff₀ (by positivity)] at h4
    linarith only [h4]

lemma ratio_limit (hf : Profile f s) :
    Tendsto (fun n => ratio (layer 1 n) (maximum f n)) atTop (𝓝 1) := by
  have ht := (((maximum_limit hf).mul
    ((log_limit.comp (layer_limit one_pos)).inv_tendsto_atTop.pow 2)).const_mul 2).const_sub 1
  norm_num at ht
  apply ht.congr'
  filter_upwards [(layer_limit one_pos).eventually positive] with n hk
  obtain ⟨hp,hl⟩ := hk
  simp only [ratio,gapDeficit,unit,Function.comp_apply,Pi.inv_apply]
  field_simp
  ring

lemma scale_limit (hf : Profile f s) :
    Tendsto (fun n => scale (maximum f n)/size (layer 1 n)) atTop (𝓝 1) := by
  have h := ratio_limit hf
  have ht := ((h.log one_ne_zero).mul (log_limit.comp (layer_limit one_pos)).inv_tendsto_atTop).add_const 2
  rw [mul_zero,zero_add] at ht
  have hu := (h.const_mul 2).div ht (by norm_num)
  norm_num at hu
  apply hu.congr'
  filter_upwards [h.eventually (lt_mem_nhds zero_lt_one),
    (layer_limit one_pos).eventually positive] with n hm hk
  let M := maximum f n
  let K := layer 1 n
  have hp : 0 < (K:ℝ) := hk.1
  have hl : 0 < log K := hk.2
  have hx : 0 < 2*(M:ℝ) := by
    simpa using (lt_div_iff₀ (sq_pos_of_pos hp)).mp (show 0 < 2*(M:ℝ)/(K:ℝ)^2 from hm)
  change 2*ratio K M/(log (ratio K M)*(log K)⁻¹+2) = scale M/size K
  unfold ratio scale size
  rw [log_div hx.ne' (by positivity),log_pow]
  push_cast
  rw [show (log (2*M)-2*log K)*(log K)⁻¹+2 = log (2*M)/log K by field_simp]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

end RulerInterval.Critical
#print axioms RulerInterval.Critical.scale_limit
