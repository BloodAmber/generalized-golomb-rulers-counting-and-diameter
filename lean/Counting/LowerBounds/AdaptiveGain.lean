import Counting.Interval.ReadyRate
import Probability.Windows.WindowUpper
namespace RulerInterval
open Real Finset RulerWindowTV Rounding
noncomputable section
variable {K r s : ℕ} {t c : ℝ}

def empiricalRaw (u : (Fin r → ℕ) → ℝ) (g : List ℕ) :=
  cumulative (block r u) g.reverse / ((g.length-r+1:ℕ):ℝ)

def mixError (K r s : ℕ) := 2*((3/4:ℝ)^((s+1)/2)+6*r/((K:ℝ)+1))

def tolerance (K r s : ℕ) (c t : ℝ) :=
  2*mixError K r s + 32*t*(s+r:ℕ) + 24*(s+r:ℕ)/(c*(K:ℝ)^2)

lemma rounded_bound (K : ℕ) {u : (Fin r → ℕ) → ℝ} (hr : 1 ≤ r)
    (hb : ∀ w, |u w| ≤ 1) : |roundedMean K u| ≤ 1 := by
  have h : IsProb (target K r) := by
    cases r with
    | zero => omega
    | succ r => exact rounded_prob K r
  unfold roundedMean
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans _ h.sum_eq_one.le
  apply sum_le_sum
  intro w _
  rw [abs_mul,abs_of_nonneg (h.nonneg w)]
  exact mul_le_of_le_one_right (h.nonneg w) (hb _)

lemma gain_numeric {m k b z v e p q : ℝ} (hc : 0 < c) (hk : 0 < k)
    (ht : 0 < t) (hp : 0 < p) (he : 0 ≤ e) (hb : |b| ≤ 1)
    (hm : c/4*k^2 ≤ m) (hq : 0 ≤ m-q) (hl : m-q ≤ p) (hh : m ≤ 2*q)
    (hz : v-m*(b+e)-2*p ≤ p*z)
    (ha : b+(2*e+32*t*p+24*p/(c*k^2)) < v/q) :
    16*t*m ≤ z := by
  have hq' : 0 < q := by linarith [show 0 < c/4*k^2 by positivity]
  rw [lt_div_iff₀ hq'] at ha
  have hx : 3*p ≤ 24*p/(c*k^2)*q := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hm hp.le,mul_le_mul_of_nonneg_right hh hp.le]
  apply le_of_mul_le_mul_left _ hp
  linarith [mul_le_mul_of_nonneg_left hh he,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ t*p by positivity),
    mul_le_mul_of_nonneg_right (abs_le.mp hb).2 hq]

lemma adaptive_gain (hc : 0 < c) (hk : 0 < (K:ℝ)) (ht : 0 < t)
    (hr : 1 ≤ r) (hs : (r:ℝ) ≤ c/8*(K:ℝ)^2)
    {u : (Fin r → ℕ) → ℝ} (hb : ∀ w, |u w| ≤ 1)
    {g : List ℕ} (hm : c/4*(K:ℝ)^2 ≤ g.length)
    (ha : roundedMean K u + tolerance K r s c t < empiricalRaw u g) :
    16*t*g.length ≤ innovation K (strategy K (s+r) (block r u)) g.reverse := by
  have hp : 0 < s+r := by omega
  have ht' := strategy_gain K hp (block_bound hb) (horizon_bound K s hb) g.reverse
  rw [List.length_reverse] at ht'
  have hrm : 2*r ≤ g.length := by
    exact_mod_cast (show 2*(r:ℝ) ≤ g.length by linarith)
  refine gain_numeric hc hk ht (Nat.cast_pos.mpr hp)
    (show 0 ≤ mixError K r s by unfold mixError; positivity)
    (rounded_bound K hr hb) hm ?_ ?_ ?_ ht' ha
  · rw [sub_nonneg]
    exact_mod_cast (show g.length-r+1 ≤ g.length by omega)
  · rw [sub_le_iff_le_add]
    exact_mod_cast (show g.length ≤ s+r+(g.length-r+1) by omega)
  · exact_mod_cast (show g.length ≤ 2*(g.length-r+1) by omega)

end
end RulerInterval
#print axioms RulerInterval.adaptive_gain
