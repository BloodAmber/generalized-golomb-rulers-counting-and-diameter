import Counting.LowerBounds.CriticalIntrinsic

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers Layers.Scale
open scoped Topology
variable {a b D p r s t : ℝ} {N K n : ℕ} {f : ℕ → ℕ} {q : ℕ → ℝ}
open MarkTilt
variable {d : ℝ} {m : ℕ → ℕ}

lemma lead_limit (hf : Profile f s) :
    Tendsto (fun n => (lead (maximum f n)-mainTerm 1 (layer 1 n))/size (layer 1 n))
      atTop (𝓝 (s/6)) := by
  have hh := layer_limit one_pos
  have hl := (maximum_limit hf).neg
  rw [show -(-s/6) = s/6 by ring] at hl
  have hu := hl.add (((maximum_limit hf).pow 2).mul ((log_limit.comp hh).inv_tendsto_atTop.pow 3))
  rw [zero_pow (by decide : 3 ≠ 0),mul_zero,add_zero] at hu
  have hb : ∀ᶠ n : ℕ in atTop, let M := maximum f n
      let K := layer 1 n
      let D := gapDeficit K M
      let R := (lead M-mainTerm 1 K)/size K
      (-D) ≤ R ∧ R ≤ -D+D^2*(log K)⁻¹^3 := by
    filter_upwards [(ratio_limit hf).eventually (lt_mem_nhds zero_lt_one),hh.eventually positive]
      with n hm hk
    let K := layer 1 n
    let M := maximum f n
    have hp : 0 < (K:ℝ) := hk.1
    have hy : 0 < log K := hk.2
    have hx : 0 < 2*(M:ℝ) := by
      simpa using (lt_div_iff₀ (sq_pos_of_pos hp)).mp (show 0 < 2*(M:ℝ)/(K:ℝ)^2 from hm)
    obtain ⟨h1,h2⟩ := tangent hp (by linarith : 0 < (M:ℝ))
    have hs : 0 < size K := by unfold size; positivity
    have h3 : -gapDeficit K M*size K = ((M:ℝ)-(K:ℝ)^2/2)*log K := by
      unfold gapDeficit unit size
      field_simp
      ring
    have h4 : (gapDeficit K M)^2*(log K)⁻¹^3*size K =
        ((M:ℝ)-(K:ℝ)^2/2)^2/(K:ℝ)^2 := by
      unfold gapDeficit unit size
      field_simp
      ring
    change -gapDeficit K M ≤ (lead M-mainTerm 1 K)/size K ∧
      (lead M-mainTerm 1 K)/size K ≤ -gapDeficit K M+(gapDeficit K M)^2*(log K)⁻¹^3
    rw [le_div_iff₀ hs,div_le_iff₀ hs,add_mul,h3,h4]
    constructor <;> linarith only [h1,h2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

theorem intrinsic_count
    (hf : Tendsto (fun i : ℕ => ((f i:ℝ)-i)*(log i)^2/i) atTop (𝓝 s)) :
    Tendsto (fun n => let M := (maximum f n:ℝ)
      (log (sets n f).card-M/2*(log (2*M)-1))/(4*M/log (2*M)))
      atTop (𝓝 (π^2/6)) := by
  have hc : Tendsto (value f) atTop (𝓝 (π^2/6+s/6)) := by
    unfold value mainTerm
    simpa using coefficient hf
  have ht := (hc.sub (lead_limit hf)).div (scale_limit hf) one_ne_zero
  rw [add_sub_cancel_right,div_one] at ht
  apply ht.congr'
  filter_upwards [(layer_limit one_pos).eventually positive] with n hk
  have hs : 0 < size (layer 1 n) := div_pos (sq_pos_of_pos hk.1) hk.2
  change ((log (sets n f).card-mainTerm 1 (layer 1 n))/size (layer 1 n)-
    (lead (maximum f n)-mainTerm 1 (layer 1 n))/size (layer 1 n)) /
    (scale (maximum f n)/size (layer 1 n)) = (log (sets n f).card-lead (maximum f n))/scale (maximum f n)
  rw [← sub_div,sub_sub_sub_cancel_right,div_div_div_cancel_right₀ hs.ne']

end RulerInterval.Critical
#print axioms RulerInterval.Critical.intrinsic_count
