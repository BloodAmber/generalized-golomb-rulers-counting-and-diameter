import Counting.Complements.MatchWidth
import Counting.Complements.MatchColumns

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph

lemma width_lower (hu : 2*(i+1) ≤ K+2) (u : Population K t) :
    (i:ℝ)*K ≤ 2*((labels (i+1) u).n:ℝ) := by
  change (i:ℝ)*K ≤ 2*((parts (i+1) u).length:ℝ)
  rw [width (by omega) hu]
  exact_mod_cast (show i*K ≤ 2*(1+t+(i+1-1)*(K+2-(i+1))) by
    have h := Nat.mul_le_mul_left i (show K ≤ 2*(K+2-(i+1)) by omega)
    rw [Nat.add_sub_cancel]
    nlinarith)

lemma overlap_point (hi : 0 < i) (hu : 2*(i+1) ≤ K+2) (u : Population K t) :
    (matrix (i+1) u).overlap ≤ (4/(K:ℝ)) *
      Flags.both (labels (i+1) u).a (labels (i+1) u).b := by
  let F := labels (i+1) u
  have hr : 0 ≤ Flags.both F.a F.b := by unfold Flags.both; positivity
  have hk : 0 < K := by omega
  have hw : (i:ℝ)*K ≤ 2*(F.n:ℝ) := width_lower hu u
  have hn : 0 < (F.n:ℝ) := by
    have : 0 < (i:ℝ)*K := by positivity
    linarith
  change F.board.overlap ≤ 4/(K:ℝ) * Flags.both F.a F.b
  rw [F.formulas.2.2,div_le_iff₀ hn,div_mul_eq_mul_div,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  have hc : Flags.both F.u F.v ≤ (i:ℝ) := col_overlap hu u
  have hh := (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) K)).trans hw
  nlinarith [mul_le_mul_of_nonneg_left hh hr]

theorem overlap_mean (ht : t ≤ K+1) (hi : 0 < i) (hu : 2*(i+1) ≤ K+2) :
    (𝔼 u : Population K t, (matrix (i+1) u).overlap) ≤ 4 * exp 2 / i := by
  have hk : 0 < K := by omega
  refine (expect_le_expect (s:=univ) (fun u _ => overlap_point hi hu (t:=t) u)).trans ?_
  rw [← mul_expect]
  refine (mul_le_mul_of_nonneg_left (row_overlap ht hi hu) (by positivity : 0 ≤ 4/(K:ℝ))).trans ?_
  apply le_of_eq
  field_simp
  ring

lemma sum_cuts (f : ℕ → ℝ) :
    ∑ i ∈ cuts K, f i = ∑ j ∈ range (K/2), f (j+2) := by
  refine sum_bij' (fun i _ => i-2) (fun j _ => j+2) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [cuts,mem_range,mem_Icc]
  all_goals intros; first | omega | congr 1; omega

theorem overlap_sum (hk : 2 ≤ K) (ht : t ≤ K+1) :
    (∑ i ∈ cuts K, 𝔼 u : Population K t, (matrix i u).overlap) ≤
      4 * exp 2 * (1+log K) := by
  rw [sum_cuts]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (harmonic_le_one_add_log (show 1 ≤ K by omega)) (by positivity : 0 ≤ 4*exp 2))
  rw [harmonic,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (show K/2 ≤ K by omega))
    (by intros; positivity))
  apply sum_le_sum
  intro j hj
  rw [mem_range] at hj
  rw [← mul_div_assoc,mul_one]
  exact overlap_mean ht (by omega : 0 < j+1) (by omega)
end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.overlap_mean
#print axioms SlotMatch.Cut.overlap_sum
