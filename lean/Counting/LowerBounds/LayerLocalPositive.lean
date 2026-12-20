import Counting.LowerBounds.LayerLocalLower

noncomputable section
namespace RulerInterval.Layers.Scale
open Finset Real Filter
open scoped Topology
variable {a b : ℝ} {N K : ℕ} {q : ℕ → ℝ}

open Greedy
variable {m : ℕ → ℕ} {d t : ℝ}

theorem local_positive (hd : 0 < d)
    (hm : Tendsto (fun n => gapDeficit (layer 1 n) (m n)) atTop (𝓝 d)) :
    ∀ᶠ n in atTop, 1 < (slice n (m n)).card ∧ countAt n (m n) = (slice n (m n)).card := by
  have ht : -d < 2*√(π^2/6)*√d-d := by
    linarith [show 0 < 2*√(π^2/6)*√d by positivity]
  have hh := log_limit.comp (layer_limit one_pos)
  filter_upwards [local_lower hd hm ht,(layer_limit one_pos).eventually positive,
    hh.eventually (eventually_ge_atTop (2*d+2))] with n hn hp hl
  let K := layer 1 n
  have hk : 0 < (K:ℝ) := hp.1
  have hy : 0 < log K := hp.2
  change 2*d+2 ≤ log K at hl
  have he : d*((K:ℝ)^2/log K) ≤ mainTerm 1 K := by
    unfold mainTerm
    rw [← mul_div_assoc,div_le_iff₀ hy]
    have hs : d ≤ (log K-1/2)*log K/2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (K:ℝ))]
  change -d < (log (countAt n (m n))-mainTerm 1 K)/((K:ℝ)^2/log K) at hn
  rw [lt_div_iff₀ (by positivity)] at hn
  have hc : 1 < (slice n (m n)).card := by
    by_contra! hu
    rw [countAt,max_eq_left hu,Nat.cast_one,log_one] at hn
    linarith
  exact ⟨hc,max_eq_right hc.le⟩

end RulerInterval.Layers.Scale
#print axioms RulerInterval.Layers.Scale.local_positive
