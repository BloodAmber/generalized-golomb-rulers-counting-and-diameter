import Counting.Relative.FineTotal
import Counting.LowerBounds.DeletionRate
import Counting.LowerBounds.LayerThird

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology
variable {K n H m S : ℕ}

def scale (K : ℕ) := loss K/log K

def estimate (K H : ℕ) :=
  mainTerm 1 K + (Critical.rate 1 0 K + 2/log K)*loss K - H*(log K/6)

def margin (n H : ℕ) :=
  let K := layer 1 n
  log (total H n) - (estimate K H + 2*scale K)

lemma large_scale : Tendsto scale atTop atTop := by
  apply tendsto_atTop_mono' _ _ (unit_limit 2)
  filter_upwards [eventually_ge_atTop 1,Layers.Scale.positive] with K hk hp
  have h : (1:ℝ) ≤ K := by exact_mod_cast hk
  rw [unit,scale,loss]
  have := hp.2
  rw [div_div,← sq]
  exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)

lemma sandwich (hk : 30 ≤ layer 1 n) (hh : 2*(6*layer 1 n) ≤ H) :
    ((sets n lmCap).card:ℝ) ≤ total H n := by
  rw [← interval_transfer]
  exact Nat.cast_le.mpr (card_le_card (cut_sandwich (by omega) (by omega : layer 1 n ≤ H)).1)

theorem reliable : ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, 2*(6*layer 1 n) ≤ H → 0 ≤ margin n H →
    1 ≤ (total H n:ℝ)/(sets n lmCap).card ∧
    (total H n:ℝ)/(sets n lmCap).card ≤ 1+exp (-scale (layer 1 n)) := by
  have hh := layer_limit one_pos
  filter_upwards [hh.eventually control,hh.eventually (eventually_ge_atTop 30),
    (log_limit.comp hh).eventually (eventually_ge_atTop 12000000),
    (large_scale.comp hh).eventually (eventually_ge_atTop (log 2))] with n hc hk hl hs
  intro H hH hm
  let K := layer 1 n
  have hn := (layer_bracket one_pos n).2
  rw [one_mul] at hn
  have h := total_bound hk hl hn hH hc
  have hp := Deletion.positive_count n lmCap
  have ht := sandwich hk hH
  refine ⟨(one_le_div hp).mpr ht,?_⟩
  let x := exp (-scale K)
  have hx : 0 < x := exp_pos _
  have hu : x ≤ 1/2 := by
    rw [show x = (exp (scale K))⁻¹ from exp_neg _,one_div]
    exact inv_anti₀ (by norm_num) ((log_le_iff_le_exp (by norm_num)).mp hs)
  have he : (total H n:ℝ) - (sets n lmCap).card ≤ total H n*x^2 := by
    apply h.trans
    rw [← exp_log (hp.trans_le ht),show x^2 = exp (-scale K + -scale K) by rw [exp_add,sq],
      ← exp_add,exp_le_exp]
    change 0 ≤ log (total H n) - (estimate K H + 2*scale K) at hm
    change estimate K H ≤ _
    linarith
  apply (div_le_iff₀ hp).mpr
  change (total H n:ℝ) ≤ (1+x)*_
  have hd : (total H n:ℝ)*x^2 ≤ total H n*x/2 := by
    nlinarith [mul_le_mul_of_nonneg_left hu (mul_nonneg (hp.trans_le ht).le hx.le)]
  nlinarith [mul_le_mul_of_nonneg_right he hx.le,
    mul_le_mul_of_nonneg_left hu (mul_nonneg (hp.trans_le ht).le (sq_nonneg x))]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.reliable
