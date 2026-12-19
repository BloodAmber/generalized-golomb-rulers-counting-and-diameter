import Counting.Relative.MirrorTail

noncomputable section
namespace RulerInterval.Relative
open Finset Real Greedy Filter Topology
variable {K S : ℕ} {δ : ℝ}

lemma half_cost (hr : Ready K δ) :
    2*cost (rate K δ) (RulerInterval.price K δ) K (S/2) halfCap ≤
      cost (rate K δ) (RulerInterval.price K δ) K S lmCap := by
  unfold cost
  rw [mul_add,mul_sum]
  apply add_le_add
  · have h : 2*((S/2:ℕ):ℝ) ≤ S := by exact_mod_cast (show 2*(S/2) ≤ S by omega)
    linarith [mul_le_mul_of_nonneg_left h hr.bp.le]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hr.nn i)
  exact_mod_cast (show 2*halfCap i ≤ lmCap i by unfold halfCap lmCap; omega)

lemma wide_poly (hk : 100000 ≤ K) (h : band K S) : ((S+1:ℕ):ℝ) ≤ (K:ℝ)^4 := by
  have hw := (band_arithmetic hk h).2.2.1
  have hk' : 100000 ≤ (K:ℝ) := by exact_mod_cast hk
  unfold width at hw
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hk' (show 0 ≤ (K:ℝ)^3 by positivity),
    mul_le_mul_of_nonneg_right hk' (sq_nonneg (K:ℝ))]

theorem half_per_length (hk : 100000 ≤ K) (hl : 12000000 ≤ log K)
    (h : band K S) {m : ℕ} (hm : m ≤ S) :
    ((excessLeft (horizon K) m S).card:ℝ) ≤ exp (mainTerm (1/2) K - 300*loss K) := by
  have hk' : 30 ≤ (K:ℝ) := by exact_mod_cast (show 30 ≤ K by omega)
  have hp : 0 < log K := by linarith
  have hr := (ready_log (by linarith : 1 ≤ (K:ℝ)) (by positivity : 0 < 40/log K)
    ((div_le_one hp).mpr (by linarith)) (by rw [div_mul_cancel₀ _ hp.ne'])).1
  have h30 : 30 ≤ K := by omega
  have hh := horizon_bounds h30 hl
  have hv := wide_poly hk h
  have hn : ((S/2:ℕ):ℝ) ≤ (K:ℝ)^4 := (Nat.cast_le.mpr (by omega : S/2 ≤ S+1)).trans hv
  apply (half_tail hr h30 hl hn hh.1 le_rfl m).trans
  have hb : (m:ℝ)+1 ≤ exp (4*loss K) := by
    simpa using poly_bound h30 hl (n:=m+1) ((Nat.cast_le.mpr (by omega : m+1 ≤ S+1)).trans hv)
  have hc : (K:ℝ) ≤ exp (4*loss K) :=
    poly_bound h30 hl (le_self_pow₀ (by linarith) (by decide))
  apply (mul_le_mul_of_nonneg_right (mul_le_mul hb hc (by positivity) (by positivity))
    (exp_pos _).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  have hw := (half_cost (S:=S) hr).trans
    (cost_at_width h30 hl (band_arithmetic hk h).2.2.1 hr rfl)
  have he : mainTerm 1 K = 2*mainTerm (1/2) K := by unfold mainTerm; ring
  linarith [hh.2.1,(loss_bounds h30 hl).2.1]

end RulerInterval.Relative
#print axioms RulerInterval.Relative.half_per_length
