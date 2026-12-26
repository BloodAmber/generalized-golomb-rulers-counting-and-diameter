import Counting.Complements.MatchColSize
import Counting.Complements.MatchRowSize
import Counting.Complements.MatchNumeric

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs

lemma matrix_estimates (ht : t ≤ K) (hi : 0 < i) (hu : 2*(i+1) ≤ K+2)
    (w : Population K t) :
    let M := matrix (i+1) w
    M.mean * M.crowd ≤ 8/i ∧
    |2-M.mean| ≤ (6+2*(hits (K+2) i w.val:ℝ)+2*(hits (K+2) (i+1) w.val:ℝ))/i := by
  let F := labels (i+1) w
  have hw : F.n = 1+t+i*(K+1-i) := by
    change (parts (i+1) w).length = _
    rw [width (by omega) hu,Nat.add_sub_cancel,show K+2-(i+1)=K+1-i by omega]
  have hn : (i:ℝ)*(K+1-i:ℕ) ≤ F.n := by
    rw [hw]
    exact_mod_cast (show i*(K+1-i) ≤ 1+t+i*(K+1-i) by omega)
  have he : (F.n:ℝ) ≤ (i:ℝ)*(K+1-i:ℕ)+3*(K+1-i:ℕ) := by
    rw [hw]
    exact_mod_cast (show 1+t+i*(K+1-i) ≤ i*(K+1-i)+3*(K+1-i) by omega)
  change F.board.mean * F.board.crowd ≤ _ ∧ |2-F.board.mean| ≤ _
  rw [F.formulas.1,F.formulas.2.1]
  have pos {n : ℕ} (f : Fin n → Bool) : 0 ≤ Flags.size f := by
    unfold Flags.size
    positivity
  exact numeric (pos _) (pos _) (pos _) (pos _) (by positivity)
    (by exact_mod_cast (show i ≤ K+1-i by omega)) (row_size hi hu w) (col_size hi hu w) hn he

theorem crowd_sum (hk : 2 ≤ K) (ht : t ≤ K) :
    (∑ i ∈ cuts K, 𝔼 w : Population K t, (matrix i w).mean * (matrix i w).crowd) ≤
      8 * (1+log K) := by
  letI := inhabited_screen (by omega : 0 < K) (by omega : t ≤ K+1)
  apply harmonic_cuts hk (by norm_num)
  intro i hi hu
  exact expect_le univ_nonempty (fun w _ => (matrix_estimates ht hi hu w).1)

theorem discrepancy_sum (hk : 2 ≤ K) (ht : t ≤ K) :
    (∑ i ∈ cuts K, 𝔼 w : Population K t, |2-(matrix i w).mean|) ≤
      14 * (1+log K) := by
  letI := inhabited_screen (by omega : 0 < K) (by omega : t ≤ K+1)
  apply harmonic_cuts hk (by norm_num)
  intro i hi hu
  refine (expect_le_expect fun w _ => (matrix_estimates ht hi hu w).2).trans ?_
  simp only [div_eq_mul_inv,← expect_mul,expect_add_distrib,Fintype.expect_const,← mul_expect]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith [screened_hits hk ht hi (by omega),screened_hits hk ht (by omega : 0 < i+1) hu]
end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.crowd_sum
#print axioms SlotMatch.Cut.discrepancy_sum
