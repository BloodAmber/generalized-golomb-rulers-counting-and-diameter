import Counting.Relative.LengthCount
import Counting.Relative.Saturation

noncomputable section
namespace RulerInterval.LengthTilt
open Greedy Finset Real
variable {K n : ℕ} {δ : ℝ}
local notation "β" => rate K δ
local notation "V" => reduced K δ

open Relative Filter

def capacity (K n : ℕ) : ℝ :=
  n + ∑ i ∈ Icc 1 K, (lmCap i:ℝ)*((K:ℝ)-i)

theorem capacity_eq (K n : ℕ) :
    capacity K n = (n:ℝ) + (K:ℝ)*(K-1)*(K-2)/6 := by
  have he : ∑ i ∈ Icc 1 K, (lmCap i:ℝ)*((K:ℝ)-i) =
      ∑ i ∈ Icc 1 K, (((K:ℝ)+1)*i-(i:ℝ)^2-K) := by
    refine sum_congr rfl fun i hi => ?_
    rw [lmCap,Nat.cast_sub (mem_Icc.mp hi).1,Nat.cast_one]
    ring
  rw [capacity,he,sum_sub_distrib,sum_sub_distrib,← mul_sum,linear_sum,square_sum,
    sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  ring

lemma discount (b : ℝ) :
    totalBill K n δ lmCap b = cost β (price K δ) K n lmCap -
      β/4 * (capacity K n - (K:ℝ)*b) := by
  have he : ∑ i ∈ Icc 1 K, (lmCap i:ℝ)*V i =
      ∑ i ∈ Icc 1 K, ((lmCap i:ℝ)*price K δ i - β/4*((lmCap i:ℝ)*((K:ℝ)-i))) := by
    refine sum_congr rfl fun i hi => ?_
    rw [reduced,if_pos hi]
    ring
  rw [totalBill,cost,cost,he,sum_sub_distrib,← mul_sum,capacity]
  ring

theorem length_tail : ∀ᶠ n : ℕ in atTop,
    let K := RulerInterval.layer 1 n
    ∀ b : ℝ, ((smallSets n lmCap b).card:ℝ) ≤
      (sets n lmCap).card * exp (123*loss K - log K/K/4*(capacity K n - (K:ℝ)*b)) := by
  filter_upwards [lower_precision one_pos lower_linear,
    (layer_limit one_pos).eventually (eventually_ge_atTop 30),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (layer_limit one_pos))).eventually (eventually_ge_atTop 12000000)] with n h hk hl
  intro K b
  change 30 ≤ K at hk
  change 12000000 ≤ log K at hl
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  have hp : 0 < log K := by linarith
  have hn : (n:ℝ) ≤ width K := by
    have he : (n:ℝ) ≤ 1*((K:ℝ)+1)^3/3 := (layer_bracket one_pos n).2
    unfold width
    nlinarith
  have hlow : mainTerm 1 K ≤ log (sets n lmCap).card + loss K := by
    have hh := h (1/log K) (by change 1 ≤ 1/log K*(log K+1)
                               rw [div_mul_eq_mul_div,one_mul,one_le_div hp]; linarith)
    change mainTerm 1 K ≤ log (sets n lmCap).card + 1*(1/log K)*(K:ℝ)^2 at hh
    rw [show 1*(1/log K)*(K:ℝ)^2 = loss K by unfold loss; ring] at hh
    exact hh
  have ha : 0 < ((sets n lmCap).card:ℝ) := by
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨∅,by simp [sets,Marks.sorted,Marks.differences]⟩)
  have hr := (ready_log (by linarith : 1 ≤ (K:ℝ)) (by positivity : 0 < 40/log K)
    ((div_le_one hp).mpr (by linarith)) (by rw [div_mul_cancel₀ _ hp.ne'])).1

  by_cases hb : 0 ≤ b
  · have hm := profile_factor hk hl hn
    have hu : 1+(n:ℝ)*(n+1)*K ≤ exp (2*loss K) :=
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith : 1 ≤ (K:ℝ)))).trans hm
    apply (count hr n lmCap hb).trans
    apply (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans
    rw [← exp_add,discount,← exp_log ha,← exp_add,exp_le_exp]
    have ht := cost_at_width hk hl hn hr rfl
    unfold rate at *
    linarith
  have he : smallSets n lmCap b = ∅ := by
    ext A
    simp [smallSets,show ¬ (gaps A:ℝ) ≤ b from fun h' => hb ((Nat.cast_nonneg _).trans h')]
  rw [he,card_empty,Nat.cast_zero]
  positivity

end RulerInterval.LengthTilt
#print axioms RulerInterval.LengthTilt.capacity_eq
#print axioms RulerInterval.LengthTilt.length_tail
