import Counting.Interval.IntervalPrices

namespace RulerInterval
open Real Filter
noncomputable section

def layer (c : ℝ) (n : ℕ) : ℕ := ⌊((3*(n:ℝ)/c)^(1/3:ℝ))⌋₊

theorem layer_bracket {c : ℝ} (hc : 0 < c) (n : ℕ) :
    c*(layer c n:ℝ)^3/3 ≤ (n:ℝ) ∧ (n:ℝ) ≤ c*((layer c n:ℝ)+1)^3/3 := by
  set x : ℝ := 3*(n:ℝ)/c
  have hx : 0 ≤ x := div_nonneg (by positivity) hc.le
  set y : ℝ := x^(1/3:ℝ)
  have hy : 0 ≤ y := rpow_nonneg hx _
  have hy3 : y^3 = x := by
    rw [show y = x^(1/3:ℝ) from rfl, ← rpow_natCast, ← rpow_mul hx]
    norm_num
  have hfl : (layer c n:ℝ) ≤ y := Nat.floor_le hy
  have hfu : y ≤ (layer c n:ℝ) + 1 := (Nat.lt_floor_add_one y).le
  have hl : (layer c n:ℝ)^3 ≤ x := by
    rw [← hy3]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 3
  have hu : x ≤ ((layer c n:ℝ) + 1)^3 := by
    rw [← hy3]
    exact pow_le_pow_left₀ hy hfu 3
  rw [le_div_iff₀ hc] at hl
  rw [div_le_iff₀ hc] at hu
  constructor <;> linarith

theorem layer_limit {c : ℝ} (hc : 0 < c) : Tendsto (layer c) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨⌊c*(b:ℝ)^3/3⌋₊ + 1, fun a ha => ?_⟩
  by_contra hlt
  push_neg at hlt
  have hle : (layer c a:ℝ) + 1 ≤ (b:ℝ) := by exact_mod_cast hlt
  have hpow : ((layer c a:ℝ) + 1)^3 ≤ (b:ℝ)^3 :=
    pow_le_pow_left₀ (by positivity) hle 3
  have hbr : (a:ℝ) ≤ c*((layer c a:ℝ) + 1)^3/3 := (layer_bracket hc a).2
  have hlt1 : c*(b:ℝ)^3/3 < (⌊c*(b:ℝ)^3/3⌋₊:ℝ) + 1 := Nat.lt_floor_add_one _
  have hle2 : (⌊c*(b:ℝ)^3/3⌋₊:ℝ) + 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have hmul : c*((layer c a:ℝ) + 1)^3/3 ≤ c*(b:ℝ)^3/3 := by
    have : 0 ≤ c/3 := by positivity
    nlinarith
  linarith

end
end RulerInterval

#print axioms RulerInterval.layer_limit
#print axioms RulerInterval.layer_bracket
