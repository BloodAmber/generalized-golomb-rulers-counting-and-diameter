import Counting.Complements.BandRatios

namespace LocalChain
open Finset Real
noncomputable section

variable {Ω : Type}

namespace Chain
variable (s : Chain Ω)

def window (n m : ℕ) := exp (∑ j ∈ range n, s.logStep (j-2*m) (min j (2*m)))

variable {s} {q ε : ℝ}

lemma window_prod (h : s.Good q ε) (n m : ℕ) :
    s.window n m = ∏ j ∈ range n,
      s.Z (j-2*m) (min j (2*m)+1) / s.Z (j-2*m) (min j (2*m)) := by
  rw [window,Real.exp_sum]
  apply prod_congr rfl
  intro j _
  rw [logStep,exp_sub,exp_log (Z_pos h _ _),exp_log (Z_pos h _ _)]

theorem window_bound (h : s.Good q ε) (n m : ℕ) :
    |log (s.Z 0 n / s.window n m)| ≤ n * ((2*ε/q^4)^m/q) := by
  have ht : log (s.Z 0 n) = ∑ j ∈ range n, s.logStep 0 j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,← ih,logStep]
      ring
  rw [window,log_div (Z_pos h _ _).ne' (exp_pos _).ne',log_exp,ht,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul,← card_range n,← sum_const,card_range]
  apply sum_le_sum
  intro j _
  rcases le_total j (2*m) with hle|hle
  · have hp := h.pos
    have hz := h.nonneg
    rw [Nat.sub_eq_zero_of_le hle,min_eq_left hle,sub_self,abs_zero]
    positivity
  · rw [min_eq_right hle]
    have hg := forget h (j-2*m) m
    rwa [Nat.sub_add_cancel hle] at hg

open Filter Topology

theorem window_limit (S : ℕ → Chain Ω) (m : ℕ → ℕ)
    (h : ∀ᶠ n in atTop, (S n).Good q ε)
    (hr : Tendsto (fun n : ℕ => (n:ℝ)*(2*ε/q^4)^m n) atTop (𝓝 0)) :
    Tendsto (fun n => (S n).Z 0 n / (S n).window n (m n)) atTop (𝓝 1) := by
  have hd := hr.div_const q
  rw [zero_div] at hd
  have ht : Tendsto (fun n => log ((S n).Z 0 n / (S n).window n (m n))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [h,hd.eventually (gt_mem_nhds hδ)] with n hn he
    rw [Real.dist_eq,sub_zero]
    apply (window_bound hn n (m n)).trans_lt
    rwa [← mul_div_assoc]
  have g := ht.rexp
  rw [exp_zero] at g
  apply g.congr'
  filter_upwards [h] with n hn
  exact exp_log (div_pos (Z_pos hn _ _) (exp_pos _))

end Chain
end
end LocalChain
#print axioms LocalChain.Chain.window_prod
#print axioms LocalChain.Chain.window_bound
#print axioms LocalChain.Chain.window_limit
