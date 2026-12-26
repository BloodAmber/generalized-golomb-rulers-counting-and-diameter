import Counting.Complements.MatchSecond
import Counting.Complements.SteinTilt

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open ComplementPairs.Stage.Threshold Adjacency Greedy Real

def cuts (K : ℕ) := Icc 2 ((K+2)/2)
def reference (K : ℕ) : ℝ := 2 * (K/2 : ℕ)
def statistic (K : ℕ) (w : List ℕ) := (segSums w).count (K+3)

/-- The resampling identities are hypotheses, one per cut. -/
theorem second_if_resampled {Ω : Type} [Fintype Ω] [Nonempty Ω] {K t : ℕ}
    (hk : 2 ≤ K) (w : Ω → List ℕ) (hw : ∀ a, w a ∈ validWords (K+2) (gaps K t))
    (B : ℕ → Ω → Board)
    (he : ∀ i ∈ cuts K, resamples (statistic K ∘ w) (boundary (K+2) i ∘ w) (B i)) :
    |(𝔼 a, if statistic K (w a) ≤ K+2 then (1:ℝ) else 0) -
       ∑ j ∈ range (K+3), RulerInterval.Pairs.poisson (reference K) j| ≤
      (∑ i ∈ cuts K, 𝔼 a, localError (B i a) 2 (reference K)) +
      (𝔼 a, (middle (K+2) (w a) : ℝ)) * (7/√(reference K)) := by
  have hm : 1 ≤ reference K := by
    unfold reference
    exact_mod_cast (show 1 ≤ 2*(K/2) by omega)
  have hu : ∑ _i ∈ cuts K, (2:ℝ) = reference K := by
    have hc : (cuts K).card = K/2 := by rw [cuts,Nat.card_Icc]; omega
    rw [sum_const,hc,nsmul_eq_mul,reference,mul_comm]
  have ha := tail_sum (reference K) 1 (K+2)
  have hz : ∀ j, angle 1 (K+2) j = if j ≤ K+2 then 1 else 0 := by simp [angle]
  have ht : tail (reference K) 1 (K+2) =
      ∑ j ∈ range (K+3), RulerInterval.Pairs.poisson (reference K) j := by
    apply sum_congr rfl
    intro j hj
    rw [hz,if_pos (by rw [mem_range] at hj; omega),one_mul]
  rw [ht] at ha
  have h := local_compare (cuts K) (fun i => boundary (K+2) i ∘ w) (statistic K ∘ w)
    (middle (K+2) ∘ w) B (fun _ => 2) (fun a => second_count (hw a)) he hm hu
    (fun j => by rw [hz]; split <;> norm_num) ha
  simpa only [Function.comp_apply,hz] using h

end
end SlotMatch
#print axioms SlotMatch.second_if_resampled
