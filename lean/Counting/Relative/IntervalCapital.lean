import Counting.Relative.IntervalTilt

noncomputable section
namespace RulerInterval.Relative
open Greedy Finset Real LMTransfer
variable {K n : ℕ} {δ : ℝ}
local notation "β" => rate K δ
local notation "W" => RulerInterval.price K δ
local notation "Y" => height K δ

def stake (K : ℕ) (δ : ℝ) (d : ℕ) (l : List ℕ) :=
  mass (rate K δ) (RulerInterval.price K δ) (height K δ) K l *
    exp (((segSums l.reverse).count d:ℝ)*(log K/6))

lemma stake_nn (h : Ready K δ) (d : ℕ) (l : List ℕ) : 0 ≤ stake K δ d l :=
  mul_nonneg (mass_nn (fun i => (zero_lt_one.trans (h.hp i)).le) _ _ _ _) (exp_pos _).le

lemma stake_step (h : Ready K δ) (hk : 30 ≤ K) (hl : 12000000 ≤ log K)
    (hn : (n:ℝ) ≤ (K:ℝ)^4) {l : List ℕ} (hp : ∀ x ∈ l.reverse, 0 < x)
    (hv : legalTo K l.reverse) (d : ℕ) :
    ∑ x ∈ Icc 1 n, stake K δ d (l++[x]) ≤ stake K δ d l := by
  let y := l.reverse.head?.getD K
  let a := -(β*l.sum + RulerInterval.charge W l.reverse) +
    ((segSums l.reverse).count d:ℝ)*(log K/6)
  have hr := mul_le_mul_of_nonneg_right (interval_row h hk hl hn hp hv y d) (exp_pos a).le
  rw [sum_mul] at hr
  apply le_trans _ (hr.trans (le_of_eq ?_))
  · apply sum_le_sum
    intro x hx
    have hc := RulerInterval.charge_step h.nn (K:=K) (fun i hi => if_neg hi) (mem_Icc.mp hx).1 l.reverse
    simp only [stake,mass,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.sum_append,List.sum_singleton,Nat.cast_add,List.head?_cons,Option.getD_some,
      segSums,List.count_append,term,mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (zero_lt_one.trans (h.hp x)).le
    apply exp_le_exp.mpr
    unfold a y
    linarith
  · simp only [stake,mass,mul_assoc,← exp_add]; rfl

end RulerInterval.Relative
#print axioms RulerInterval.Relative.stake_step
