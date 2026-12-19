import Counting.Interval.IntervalEstimate
import Counting.LowerBounds.BlendTree

noncomputable section
namespace RulerInterval.Blend
open Finset Real
variable {k r i j d : ℕ}

variable {m n : ℕ}

def exponent (k r m : ℕ) :=
  (m:ℝ) * (log (k+r:ℕ) + gain k r) - overhead k r

theorem entropy (h : Size k r) (hi : i ∈ letters k r) (G : Finset (List ℕ))
    (hg : ∀ g ∈ G, ∀ x ∈ g, x ∈ letters k r) (hl : ∀ g ∈ G, g.length = m)
    (hc : ∀ g ∈ G, ∀ x, g.count x ≤ x)
    (hw : 1/2 ≤ ∑ g ∈ G, walk k r i g) :
    exponent k r m - log (4*(k:ℝ)) ≤ log G.card := by
  let E := exponent k r m
  have hm : (∑ g ∈ G, (walk k r i g)^2) * exp E ≤ k := by
    rw [sum_mul]
    have hp : ∀ g ∈ G, walk k r i g ^2 * exp E ≤ capital k r i g * k := by
      intro g h'
      obtain ⟨hp,hu⟩ := base_bounds h (last_mem hi (hg g h'))
      apply le_trans _ (mul_le_mul_of_nonneg_left hu (capital_nn k r i g))
      rw [capital,div_mul_cancel₀ _ hp.ne',hl _ h']
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact exp_le_exp.mpr (sub_le_sub_left (path_bound h g (hg g h') (hc g h')) _)
    apply (sum_le_sum hp).trans
    rw [← sum_mul]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (square_sum_bound h hi G m hg hl)
  have hs := sum_mul_sq_le_sq_mul_sq G (fun _ => (1:ℝ)) (walk k r i)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hs
  have he : exp E ≤ 4*(k:ℝ)*G.card := by
    have hl' := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hw 2).trans hs
    linarith [mul_le_mul_of_nonneg_right hl' (exp_pos E).le,
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) G.card)]
  have hk : 0 < (k:ℝ) := (base_bounds h hi).1.trans_le (base_bounds h hi).2
  have hp : 0 < (G.card:ℝ) := pos_of_mul_pos_right ((exp_pos E).trans_le he) (by positivity)
  rw [← exp_le_exp,exp_sub,exp_log (by positivity : 0 < 4*(k:ℝ)),exp_log hp,
    div_le_iff₀ (by positivity : 0 < 4*(k:ℝ)),mul_comm]
  exact he

lemma quantitative (hr : 100 ≤ r) (hs : 10000*r ≤ k)
    (hw : (r:ℝ)*log (k+r:ℕ) ≤ (k:ℝ)/10000)
    (hm : ((k+r:ℕ):ℝ)^2/2 - 100*(r:ℝ)^2 ≤ m) :
    mainTerm 1 (k+r) + (r:ℝ)*k/10 ≤ exponent k r m - log (4*(k:ℝ)) := by
  have hr' : (100:ℝ) ≤ r := by exact_mod_cast hr
  have hk : (10000:ℝ)*r ≤ k := by exact_mod_cast hs
  have hp : 0 < (k:ℝ) := by linarith
  have ht : 0 ≤ log (k+r:ℕ) := log_nonneg (by exact_mod_cast (show 1 ≤ k+r by omega))
  have h1 : (k:ℝ)^2/3 ≤ m := by
    push_cast at hm
    nlinarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) r)]
  have h2 : (r:ℝ)*k/6 ≤ (m:ℝ)*gain k r := by
    rw [gain,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < 2*(k:ℝ))]
    linarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) r)]
  have h3 : 100*(r:ℝ)^2 * log (k+r:ℕ) ≤ (r:ℝ)*k/100 := by
    linarith [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) r)]
  have h4 : log (4*(k:ℝ)) ≤ 4*k-1 := log_le_sub_one_of_pos (by positivity)
  have h5 : ((k+r:ℕ):ℝ)/4 + 114*(r:ℝ)^2 + log (4*(k:ℝ)) ≤ (r:ℝ)*k/18 := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) r),
      mul_le_mul_of_nonneg_right hr' hp.le]
  unfold mainTerm exponent overhead
  linarith [mul_le_mul_of_nonneg_right hm ht,mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) hp.le]

end RulerInterval.Blend
#print axioms RulerInterval.Blend.entropy
#print axioms RulerInterval.Blend.quantitative
