import Counting.Relative.IntervalDepth

noncomputable section
namespace RulerInterval.Relative
open Greedy Finset Real LMTransfer
variable {K n m S : ℕ}

def width (K : ℕ) : ℝ := (K:ℝ)^3/3 + 4*(K:ℝ)^2

lemma width_le (hk : 30 ≤ K) : width K ≤ (K:ℝ)^4 := by
  have h : (30:ℝ) ≤ K := by exact_mod_cast hk
  unfold width
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg (K:ℝ)),
    mul_le_mul_of_nonneg_right h (show 0 ≤ (K:ℝ)^3 by positivity),sq_nonneg (K:ℝ)]

lemma cost_at_width (hk : 30 ≤ K) (hl : 12000000 ≤ log K) (hn : (n:ℝ) ≤ width K)
    {δ : ℝ} (hr : Ready K δ) (he : δ = 40/log K) :
    cost (rate K δ) (RulerInterval.price K δ) K n lmCap ≤ mainTerm 1 K + 120*loss K := by
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  let N₀ := K^3/3
  have h0 : 3*(N₀:ℝ) ≤ (K:ℝ)^3 := by exact_mod_cast (show 3*N₀ ≤ K^3 by unfold N₀; omega)
  have h1 : (K:ℝ)^3 ≤ 3*(N₀:ℝ)+3 := by exact_mod_cast (show K^3 ≤ 3*N₀+3 by unfold N₀; omega)
  have hb : (N₀:ℝ) ≤ 1*((K:ℝ)+1)^3/3 := by nlinarith
  have hf (i) (_ : i ∈ Icc 1 K) : (lmCap i:ℝ) ≤ 1*i+0 := by
    simp [lmCap]
  have hc := hr.cost_bound (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 0) hf
    (by linarith) hb
  have h2 : (n:ℝ) ≤ N₀+5*(K:ℝ)^2 := by unfold width at hn; nlinarith
  have h3 : rate K δ*n ≤ rate K δ*N₀+5*K*log K := by
    linarith [mul_le_mul_of_nonneg_left h2 hr.bp.le,
      congrArg (fun a : ℝ => a*K) hr.be]
  have h4 : δ*(K:ℝ)^2 = 40*loss K := by rw [he,loss]; ring
  have h5 := (loss_bounds hk hl).1
  unfold cost at *
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) K)]

lemma poly_bound (hk : 30 ≤ K) (hl : 12000000 ≤ log K) (hn : (n:ℝ) ≤ (K:ℝ)^4) :
    (n:ℝ) ≤ exp (4*loss K) := by
  apply hn.trans
  have hp : 0 < (K:ℝ) := by positivity
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
  norm_num
  linarith [(loss_bounds hk hl).2.1]

theorem per_span (hk : 30 ≤ K) (hl : 12000000 ≤ log K) (hn : (n:ℝ) ≤ width K)
    (hs : S ≤ n) (hm : (m:ℝ)+1 ≤ (K:ℝ)^4) :
    (short (horizon K) m S:ℝ) - N m S ≤ exp (mainTerm 1 K-270*loss K) := by
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  have hp : 0 < log K := by linarith
  have hr := (ready_log (by linarith : 1 ≤ (K:ℝ)) (by positivity : 0 < 40/log K)
    ((div_le_one hp).mpr (by linarith)) (by rw [div_mul_cancel₀ _ hp.ne'])).1
  have hh := horizon_bounds hk hl
  apply (interval_tail hr hk hl (hn.trans (width_le hk)) hh.1 hs m).trans
  have hb : (m:ℝ)+1 ≤ exp (4*loss K) := by
    simpa using poly_bound hk hl (n:=m+1) (by simpa using hm)
  have hc : (K:ℝ) ≤ exp (4*loss K) :=
    poly_bound hk hl (le_self_pow₀ (by linarith) (by decide))
  apply (mul_le_mul_of_nonneg_right (mul_le_mul hb hc (by positivity) (by positivity))
    (exp_pos _).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith [cost_at_width hk hl hn hr rfl,hh.2.1,(loss_bounds hk hl).2.1]

end RulerInterval.Relative
#print axioms RulerInterval.Relative.per_span
