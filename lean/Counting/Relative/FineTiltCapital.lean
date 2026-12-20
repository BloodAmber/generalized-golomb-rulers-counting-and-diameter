import Counting.Relative.FineTiltRow

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real LMTransfer
open LMScale (base base_large base_pow)
variable {K n H m S R : ℕ} {c : ℝ}

variable (h : TiltRange K R c)
include h

local notation "β" => 4*heat K c
def tiltStake (K R : ℕ) (c : ℝ) (d : ℕ) (l : List ℕ) :=
  mass (4*heat K c) (price K R c) (height K R c) (2*(R*K)) l *
    exp (((segSums l.reverse).count d:ℝ)*(log K/6) + bias K c*l.length - toll K*l.length)

lemma tiltStake_nn (d : ℕ) (l : List ℕ) : 0 ≤ tiltStake K R c d l :=
  mul_nonneg (mass_nn (fun i => (zero_lt_one.trans_le (MarkTilt.height_one (heat_pos h) (R*K) i)).le) _ _ _ _) (exp_pos _).le

lemma tiltStake_step
    (hn : (n:ℝ) ≤ (K:ℝ)^4) {l : List ℕ} (hp : ∀ x ∈ l.reverse, 0 < x)
    (hv : legalTo K l.reverse) (d : ℕ) :
    ∑ x ∈ Icc 1 n, tiltStake K R c d (l++[x]) ≤ tiltStake K R c d l := by
  let y := l.reverse.head?.getD (2*(R*K))
  let a := -(β*l.sum + RulerInterval.charge (price K R c) l.reverse) +
    ((segSums l.reverse).count d:ℝ)*(log K/6) + bias K c*l.length - toll K*l.length - toll K
  have hr := mul_le_mul_of_nonneg_right (tilt_row h hn hp hv y d) (exp_pos a).le
  rw [sum_mul] at hr
  apply le_trans _ (hr.trans (le_of_eq ?_))
  · apply sum_le_sum
    intro x hx
    have hc := RulerInterval.charge_step (MarkTilt.nn (heat_pos h) (bias K c) (R*K)) (K:=2*(R*K)) (fun i hi => if_neg hi) (mem_Icc.mp hx).1 l.reverse
    simp only [tiltStake,mass,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.sum_append,List.sum_singleton,Nat.cast_add,List.head?_cons,Option.getD_some,
      List.length_append,List.length_singleton,Nat.cast_one,segSums,List.count_append,weight,mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (zero_lt_one.trans_le (MarkTilt.height_one (heat_pos h) (R*K) x)).le
    apply exp_le_exp.mpr
    unfold a y price
    linarith
  · simp only [tiltStake,mass,mul_assoc,← exp_add]
    unfold a y
    congr 2
    ring

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.tiltStake_step
