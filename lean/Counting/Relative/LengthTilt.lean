import Counting.Relative.IntervalTotal
import Counting.LowerBounds.GapCeiling

noncomputable section
namespace RulerInterval.LengthTilt
open Greedy Finset Real
variable {K n : ℕ} {δ : ℝ}
local notation "β" => rate K δ
local notation "H" => height K δ
local notation "W" => RulerInterval.price K δ

def reduced (K : ℕ) (δ : ℝ) (d : ℕ) :=
  if d ∈ Icc 1 K then price K δ d - rate K δ / 4 * ((K:ℝ)-d) else 0

local notation "V" => reduced K δ

lemma half_price (h : Ready K δ) (x : ℕ) : W x / 2 ≤ V x := by
  by_cases hx : x ∈ Icc 1 K
  · rw [reduced,if_pos hx]
    linarith [h.lower hx]
  simp [price,reduced,hx]

lemma nn (h : Ready K δ) (x : ℕ) : 0 ≤ V x :=
  (div_nonneg (h.nn x) (by norm_num : (0:ℝ) ≤ 2)).trans (half_price h x)

def entry (K : ℕ) (δ : ℝ) (y x : ℕ) :=
  height K δ x * exp (-(3*rate K δ/4*x + rate K δ/4*K + reduced K δ x + reduced K δ (x+y)))

lemma inside (h : Ready K δ) {x : ℕ} (hx : x ∈ Icc 1 K) (y : ℕ) :
    entry K δ y x = exp (-δ - V (x+y)) := by
  have he : W x = log (H x)+δ-β*x := if_pos hx
  have hx' := zero_lt_one.trans (h.hp x)
  have hv : V x = W x - β/4*((K:ℝ)-x) := if_pos hx
  rw [entry,hv,he]
  conv_lhs => lhs; rw [← exp_log hx']
  rw [← exp_add]
  congr 1
  ring

theorem row (h : Ready K δ) (n y : ℕ) :
    ∑ x ∈ Icc 1 n, entry K δ y x ≤ H y := by
  have hp := h.bp
  have hn (x : ℕ) : 0 ≤ entry K δ y x :=
    mul_nonneg (zero_lt_one.trans (h.hp x)).le (exp_pos _).le
  have near : ∑ x ∈ Icc 1 (K-y), entry K δ y x ≤ 2/(β/4) := by
    apply le_trans _ (backward_series (by positivity : 0 < β/4) (by linarith [h.bs]) (K-y))
    refine sum_le_sum fun x hx => ?_
    obtain ⟨hl,hr⟩ := mem_Icc.mp hx
    rw [inside h (mem_Icc.mpr ⟨hl,by omega⟩),exp_le_exp,Nat.cast_sub (by omega : y ≤ K)]
    have hu := (div_le_div_of_nonneg_right (h.lower (x:=x+y) (mem_Icc.mpr ⟨by omega,by omega⟩)) (by norm_num : (0:ℝ) ≤ 2)).trans
      (half_price h _)
    rw [Nat.cast_add] at hu
    linarith [h.pos]
  have mid : ∑ x ∈ Icc (K-y+1) K, entry K δ y x ≤ ((min y K:ℕ):ℝ)*exp (-δ) := by
    refine le_trans (sum_le_sum (g:=fun _ => exp (-δ)) ?_) ?_
    · intro x hx
      obtain ⟨hl,hr⟩ := mem_Icc.mp hx
      rw [inside h (mem_Icc.mpr ⟨by omega,hr⟩),exp_le_exp]
      linarith [nn h (x+y)]
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact_mod_cast (show K+1-(K-y+1) ≤ min y K by omega)
  have far : ∑ x ∈ Icc (K+1) n, entry K δ y x ≤
      2*((K:ℝ)*(exp (-(β*K))/β)) := by
    have hu := forward_series (by positivity : 0 < 3*β/4) K n
    apply le_trans _ ((mul_le_mul_of_nonneg_left hu
      (by positivity : 0 ≤ (K:ℝ)*exp (-(β/4*K)))).trans ?_)
    · rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [entry,mul_assoc,← exp_add]
      apply mul_le_mul (h.hcap _) _ (exp_pos _).le h.kpos.le
      rw [exp_le_exp]
      linarith [nn h x,nn h (x+y)]
    rw [← mul_div_assoc,mul_assoc,← exp_add,show -(β/4*K) + -(3*β/4*K) = -(β*K) by ring]
    field_simp
    rw [div_le_div_iff₀ (by positivity) hp]
    linarith [show 0 ≤ (K:ℝ)*exp (-(β*K))*β by positivity]
  apply (split_ranges _ hn n K).trans
  apply (add_le_add ((split_ranges _ hn K (K-y)).trans (add_le_add near mid)) far).trans
  rw [show 2/(β/4) = 2*(2/(β/2)) by ring]
  linarith [h.absorb y,exp_pos (-δ)]

end RulerInterval.LengthTilt
#print axioms RulerInterval.LengthTilt.row
