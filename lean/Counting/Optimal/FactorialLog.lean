import Probability.Euler.TourFiber
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open Classical Finset TourFiber Real
namespace LMScale

def price (n : ℕ) := log (n.factorial : ℝ) / n

lemma fact_succ (n : ℕ) : log ((n+1).factorial : ℝ) =
    log (n.factorial : ℝ) + log ((n : ℝ)+1) := by
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,log_mul (by positivity)
    (by positivity), add_comm]

lemma raw_lower (n : ℕ) : (n : ℝ)*log n - n ≤ log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fact_succ, Nat.cast_add, Nat.cast_one]
    by_cases h : n = 0
    · subst n; norm_num
    have h' := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    rw [log_div (by positivity) (by positivity),div_eq_mul_inv] at h'
    have ha := mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg n)
    have hb : (n:ℝ)*(((n:ℝ)+1)*(n:ℝ)⁻¹) = (n:ℝ)+1 := by field_simp
    linarith

lemma raw_upper (n : ℕ) (hn : 1 ≤ n) :
    log (n.factorial : ℝ) ≤ (n : ℝ)*log n - n + 1 + log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [fact_succ, Nat.cast_add, Nat.cast_one]
    have h := log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
    rw [log_div (by positivity) (by positivity)] at h
    have ha := mul_le_mul_of_nonneg_left h (show 0 ≤ (n:ℝ)+1 by positivity)
    have hb : ((n:ℝ)+1)*((n:ℝ)/(n+1)) = n := by field_simp
    linarith

lemma price_mono : Monotone price := by
  refine monotone_nat_of_le_succ ?_
  intro n
  by_cases hn : n = 0
  · subst n; norm_num [price]
  have h : (n.factorial : ℝ) ≤ ((n:ℝ)+1)^n := by
    exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (Nat.le_succ n) n)
  have h' := log_le_log (by positivity) h
  rw [log_pow] at h'
  unfold price
  rw [fact_succ, Nat.cast_add, Nat.cast_one, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma price_lower (n : ℕ) (hn : 0 < n) : log n - 1 ≤ price n := by
  rw [price, le_div_iff₀ (by positivity)]
  linarith [raw_lower n]

lemma price_upper (n : ℕ) (hn : 0 < n) : price n ≤ log n - 1 + (1+log n)/n := by
  rw [price, div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
  linarith [raw_upper n hn]

lemma rebate (b : ℕ) (hb : 0 < b) :
    1 - 2*(1+log b)/b ≤ price (b^2) - price b - price b := by
  have h := price_lower (b^2) (by positivity)
  rw [Nat.cast_pow, log_pow] at h
  norm_num at h
  rw [mul_div_assoc]
  linarith [price_upper b hb]

#print axioms rebate
#print axioms price_mono

variable {X Y : Type} [Fintype X] [Fintype Y]

def width (f : X → Y) (x : X) := Nat.card {y // f y = f x}

omit [Fintype X] in
lemma ways_pos (f : X → Y) : 0 < (ways f : ℝ) := by
  unfold ways
  exact_mod_cast prod_pos (fun i _ => Nat.factorial_pos _)

lemma log_ways (f : X → Y) :
    log (ways f : ℝ) = ∑ x, price (width f x) := by
  unfold ways
  rw [Nat.cast_prod, Real.log_prod _ _ (fun _ _ => by positivity)]
  rw [← sum_fiberwise_of_maps_to (g:=f) (fun x _ => mem_univ _)]
  refine sum_congr rfl fun y _ => ?_
  let n := Nat.card {x // f x = y}
  have h : (univ.filter fun x => f x = y).card = n := by
    simp [n,Nat.card_eq_fintype_card,Fintype.card_subtype]
  calc
    _ = n * price n := by
      by_cases hn : n = 0
      · change log (n.factorial : ℝ) = _
        simp [hn]
      exact (mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)).symm
    _ = ∑ _x ∈ univ.filter (fun x => f x = y), price n := by
      rw [sum_const,nsmul_eq_mul,h]
    _ = _ := by
      refine sum_congr rfl fun x hx => ?_
      unfold width
      rw [(mem_filter.mp hx).2]

#print axioms log_ways
end LMScale
