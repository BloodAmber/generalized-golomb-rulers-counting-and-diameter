import Counting.Interval.MarkTiltLocal

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers Layers.Scale
open scoped Topology
variable {a b D p r s t : ℝ} {N K n : ℕ} {f : ℕ → ℕ} {q : ℕ → ℝ}
open MarkTilt
variable {d : ℝ} {m : ℕ → ℕ}

def target (d : ℝ) (K : ℕ) := ⌊(K:ℝ)^2/2-d*(K*unit 2 K)⌋₊

lemma target_limit (d : ℝ) :
    Tendsto (fun K => gapDeficit K (target d K)) atTop (𝓝 d) := by
  have ht := extra.const_add d
  rw [add_zero] at ht
  have hl := (log_limit.inv_tendsto_atTop.pow 2).const_mul d
  norm_num at hl
  have hb : ∀ᶠ K in atTop, d ≤ gapDeficit K (target d K) ∧
      gapDeficit K (target d K) ≤ d+((K:ℝ)*unit 2 K)⁻¹ := by
    filter_upwards [positive,hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
      with K hk hh
    obtain ⟨hp,hy⟩ := hk
    have hx : 0 < (K:ℝ)*unit 2 K := by unfold unit; positivity
    have hn : 0 ≤ (K:ℝ)^2/2-d*(K*unit 2 K) := by
      have h := mul_le_mul_of_nonneg_left hh.le (sq_nonneg (K:ℝ))
      unfold unit
      simp only [div_eq_mul_inv] at h ⊢
      linarith only [h]
    have h1 := Nat.floor_le hn
    have h2 := Nat.lt_floor_add_one ((K:ℝ)^2/2-d*(K*unit 2 K))
    unfold gapDeficit target
    rw [le_div_iff₀ hx,div_le_iff₀ hx,add_mul,inv_mul_cancel₀ hx.ne']
    constructor <;> linarith only [h1,h2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

end RulerInterval.Critical
#print axioms RulerInterval.Critical.target_limit
