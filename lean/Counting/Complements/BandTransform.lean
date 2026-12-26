import Counting.Complements.BandStripes

namespace ComplementPairs.Stage.Threshold
open Adjacency Greedy Finset Real
noncomputable section

open LocalChain

namespace BandData
variable (s : BandData)

def size := s.T/2/s.d + 1

def transform := biased s.T s.ws s.z (fun w =>
  exp (-(∑ k ∈ range s.d, s.weight k * (excess (s.T+k) (s.ws.count (s.T+k)) w:ℝ))))

lemma whole {n : ℕ} (hn : s.size ≤ n) : s.transform = s.chain.Z 0 n := by
  have hf : ∀ j ∈ s.rows, j/s.d ∈ range n := by
    intro j hj
    rw [rows,mem_range] at hj
    rw [mem_range]
    unfold size at hn
    exact lt_of_le_of_lt (Nat.div_le_div_right (by omega : j ≤ s.T/2)) (by omega)
  have he (w : List ℕ) (hw : w ∈ validWords s.T s.ws) :
      ∀ k ∈ range s.d, excess (s.T+k) (s.ws.count (s.T+k)) w =
        ∑ j ∈ s.rows, row s.T w j k := by
    intro k hk
    rw [mem_range] at hk
    obtain ⟨h,ha⟩ := (mem_validWords_iff _ s.hs w).mp hw
    have ht := s.width
    rw [excess,row_sum (by omega : 2*k < s.T) (fun x hx => s.hp x (h.mem_iff.mp hx)) ha,
      h.count_eq,Nat.add_sub_cancel_left]
    rfl
  change _ = biased s.T s.ws s.z (LocalChain.segment s.W 0 n)
  unfold transform biased
  congr 1
  apply avg_congr
  intro w hw
  congr 1
  rw [LocalChain.segment,prod_apply]
  simp only [Nat.zero_add,W,factor,← Real.exp_sum]
  rw [sum_neg_distrib]
  apply congrArg (fun x : ℝ => exp (-x))
  rw [show (∑ i ∈ range n, ∑ j ∈ s.group i, s.cost (row s.T w) j) =
    ∑ j ∈ s.rows, s.cost (row s.T w) j from sum_fiberwise_of_maps_to (g:=fun j => j/s.d) hf _]
  unfold cost
  rw [sum_comm (s:=s.rows)]
  apply sum_congr rfl
  intro k hk
  rw [he w hw k hk,Nat.cast_sum,mul_sum]

theorem transform_bound {q ε : ℝ} (h : s.chain.Good q ε) (m : ℕ) :
    |log (s.transform / s.chain.window s.size m)| ≤
      s.size * ((2*ε/q^4)^m/q) := by
  rw [s.whole le_rfl]
  exact Chain.window_bound h _ _

open Filter Topology

theorem transform_limit {q ε : ℝ} (S : ℕ → BandData) (m : ℕ → ℕ)
    (h : ∀ᶠ n in atTop, (S n).chain.Good q ε)
    (hs : ∀ᶠ n in atTop, (S n).size ≤ n)
    (hr : Tendsto (fun n : ℕ => (n:ℝ)*(2*ε/q^4)^m n) atTop (𝓝 0)) :
    Tendsto (fun n => (S n).transform / (S n).chain.window n (m n)) atTop (𝓝 1) := by
  apply (Chain.window_limit (fun n => (S n).chain) m h hr).congr'
  filter_upwards [hs] with n hn
  rw [(S n).whole hn]

end BandData

end
end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.BandData.whole
#print axioms ComplementPairs.Stage.Threshold.BandData.transform_bound
#print axioms ComplementPairs.Stage.Threshold.BandData.transform_limit
