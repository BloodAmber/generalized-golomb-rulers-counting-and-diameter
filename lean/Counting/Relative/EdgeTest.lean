import Counting.Relative.EdgeMinimum
import Counting.Relative.FineSizeCompact

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology Classical
open Layers Marks MarkTilt
variable {r : ℕ → ℕ} {ε : ℝ}

theorem greedy_test {E : Set ℝ} (hc : IsCompact E) :
    ∀ᶠ n in atTop, ∀ r, depthAt n r ∈ E → ∀ j t : ℕ, t ≤ j →
      r = j*(j+1)/2+t → LMTransfer.firstSpan (r+1) = greedySum lmCap (j+1) t + (j+2) := by
  obtain ⟨B,hB⟩ := exists_nat_gt (exp 12000000)
  let N := B+30
  apply compact_sizes hc
  intro d _ r hr
  have hh := layer_limit one_pos
  have ht := (depth_limit r hr).mul (((log_limit.comp hh).inv_tendsto_atTop).pow 2)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    hh.eventually Layers.Scale.positive,hh.eventually (eventually_ge_atTop (4*N+4))]
    with n h hk hK
  let K := layer 1 n
  obtain ⟨hk0,hl0⟩ := hk
  have heq : gapDeficit K (r n) * (log K)⁻¹ ^ 2 = ((K:ℝ)^2/2-r n)/(K:ℝ)^2 := by
    unfold gapDeficit unit
    change 0 < (K:ℝ) at hk0
    change 0 < log K at hl0
    field_simp
    ring
  change gapDeficit K (r n) * (log K)⁻¹ ^ 2 < 1/4 at h
  rw [heq,div_lt_iff₀ (sq_pos_of_pos hk0)] at h
  have hsize : N*(N+1) ≤ r n := by
    have ha : 4*(N:ℝ)+4 ≤ K := by exact_mod_cast hK
    have hb : (N:ℝ)*(N+1) ≤ r n := by nlinarith [Nat.cast_nonneg (α:=ℝ) N]
    exact_mod_cast hb
  intro j t ht hm
  have hj : N ≤ j := by
    by_contra! hu
    have : (j+1)*(j+2) ≤ N*(N+1) := Nat.mul_le_mul hu (Nat.succ_le_succ hu)
    have : (j+1)*(j+2) = j*(j+1)+2*j+2 := by ring
    omega
  have hk : 30 ≤ j := by unfold N at hj; omega
  exact edge_minimum ht hk ((le_log_iff_exp_le (by positivity)).mpr
    (hB.le.trans (Nat.cast_le.mpr (by unfold N at hj; omega)))) hm

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.greedy_test
