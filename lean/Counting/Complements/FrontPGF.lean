import Counting.Complements.FrontSeed
import Counting.Complements.FrontRank

namespace ComplementPairs.Stage
open Adjacency Finset Greedy
noncomputable section

def bandPower (h : ℕ) (z : ℕ → ℝ) : RowTest :=
  fun _ r => ∏ k ∈ range (h+1), z k ^ r k

/-- Full joint generating function of distances in a band, without conditioning on
the adjacent-pair counts. -/
theorem band_pgf {T h : ℕ} {ws : List ℕ} (hs : ws.Pairwise (· ≤ ·))
    (hp : ∀ y ∈ ws, 0 < y) (hn : 0 < (validWords T ws).length) (hh : 2*h < T)
    (z : ℕ → ℝ) :
    avg (validWords T ws) (fun w =>
      ∏ k ∈ range (h+1), z k ^ (segSums w).count (T+k)) =
    (∏ k ∈ range (h+1), z k ^ ws.count (T+k)) *
      evaluateRows T h ws (bandPower h z) := by
  rw [← evaluate_rows hs hp hn hh,← avg_scale]
  apply avg_congr
  intro w hw
  obtain ⟨hperm,ha⟩ := (mem_validWords_iff T hs w).mp hw
  have hp' := fun a (ha : a ∈ w) => hp a (hperm.mem_iff.mp ha)
  unfold prefixWeight bandPower
  rw [prod_comm (s:=range (T/2+1)),← prod_mul_distrib]
  apply prod_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [row_sum (by omega : 2*k<T) hp' ha,hperm.count_eq,pow_add,← prod_pow_eq_pow_sum]
  simp only [bandRow,if_pos (by omega : k ≤ h)]

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.band_pgf
#print axioms ComplementPairs.Stage.frontier_rank
