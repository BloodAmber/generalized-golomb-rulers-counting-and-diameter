import Counting.LowerBounds.LayerInventoryScale

noncomputable section
namespace RulerInterval.Layers.Scale
open Finset Real Filter
open scoped Topology
variable {a b : ℝ} {N K : ℕ} {q : ℕ → ℝ}

def benefit (N : ℕ) (a b H : ℝ) (K : ℕ) :=
  ((base N a b K:ℝ)-2*width N a K)*(2*radius a K*H)

def profit (N : ℕ) (a b H : ℝ) (K : ℕ) :=
  benefit N a b H K - 8*(width N a K:ℝ)^2 - 6*K

lemma benefit_limit (ha : 0 < a) (hb : 0 ≤ b) (hn : 0 < N) (H : ℝ) :
    Tendsto (fun K => benefit N a b H K/((K:ℝ)*unit 1 K)) atTop (𝓝 (2*a*H)) := by
  have ht := (offset_limit ha hb hn).mul (((radius_limit ha.le).const_mul 2).mul_const H)
  rw [one_mul] at ht
  exact ht.congr fun K => by unfold benefit; ring

theorem profit_limit (ha : 0 < a) (hb : 0 ≤ b) (hn : 0 < N) (H : ℝ) :
    Tendsto (fun K => profit N a b H K/((K:ℝ)*unit 1 K)) atTop (𝓝 (2*a*H)) := by
  have hw := width_limit ha.le N
  have ht := ((benefit_limit ha hb hn H).sub (((coarse hw).mul hw).const_mul 8)).sub
    ((unit_limit 1).inv_tendsto_atTop.const_mul 6)
  simp only [zero_mul,mul_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards [positive] with K hk
  unfold profit
  have hp := hk.1
  simp only [sub_div,Pi.inv_apply]
  rw [mul_comm (6:ℝ) K,mul_div_mul_left _ _ hp.ne']
  ring

lemma penalty_pos (ha : 0 < a) (hb : 0 ≤ b) (hn : 0 < N) (H : ℝ) :
    ∀ᶠ K in atTop, 0 ≤ gridPenalty K (base N a b K) (width N a K) (2*radius a K*H) := by
  have ht : Tendsto (fun K => benefit N a b H K/(K:ℝ)^2) atTop (𝓝 0) := by
    have hu := (benefit_limit ha hb hn H).mul log_limit.inv_tendsto_atTop
    rw [mul_zero] at hu
    apply hu.congr'
    filter_upwards [positive] with K hk
    obtain ⟨h1,h2⟩ := hk
    dsimp [unit]
    field_simp
    ring
  filter_upwards [positive,ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with K hk hh
  have h := (div_lt_iff₀ (sq_pos_of_pos hk.1)).mp hh
  unfold gridPenalty
  unfold benefit at h
  linarith [sq_nonneg (width N a K:ℝ),hk.1]

end RulerInterval.Layers.Scale
#print axioms RulerInterval.Layers.Scale.profit_limit
#print axioms RulerInterval.Layers.Scale.penalty_pos
