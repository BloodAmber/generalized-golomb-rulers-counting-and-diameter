import Counting.Complements.MatchLeadRows
import Counting.Complements.MatchLeftover

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {K t j : ℕ}

open Real LastExit.BalancedDigraph

private lemma lead_overlap_point (hj : 0 < j) (hu : 2*(j+1) ≤ K+2) (w : Population K t) :
    (lead (j+1) w).overlap ≤ (4/(K:ℝ)) *
      Flags.both (leadFlags (j+1) w).a (leadFlags (j+1) w).b := by
  let F := leadFlags (j+1) w
  have hr : 0 ≤ Flags.both F.a F.b := by unfold Flags.both; positivity
  have hk : 0 < K := by omega
  have hw : (j:ℝ)*K ≤ 2*(F.n:ℝ) := width_lower hu w
  have hn : 0 < (F.n:ℝ) := by
    have : 0 < (j:ℝ)*K := by positivity
    linarith
  change F.board.overlap ≤ 4/(K:ℝ) * Flags.both F.a F.b
  rw [F.formulas.2.2, div_le_iff₀ hn, div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  have hc : Flags.both F.u F.v ≤ (j:ℝ) := col_overlap hu w
  have hh := (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) K)).trans hw
  nlinarith [mul_le_mul_of_nonneg_left hh hr]

private lemma early_filter_le (T j : ℕ) (w : Word) :
    (early T (j+1) w).filter (fun a => decide (stage T a < j)) = early T j w := by
  unfold early
  rw [List.filter_filter]
  congr 1
  funext a
  by_cases h : stage T a < j
  · have h1 : stage T a < j + 1 := by omega
    simp [h, h1]
  · simp [h]

private lemma lead_both_le_residual (hj : 2 ≤ j) (hu : 2*(j+1) ≤ K+2) (w : Population K t) :
    Flags.both (leadFlags (j+1) w).a (leadFlags (j+1) w).b ≤ (residual (K+2) (j-1) w.val : ℝ) := by
  have hv : K + 3 + 1 - (j + 1) = K + 3 - j := by omega
  let v := K+3-j
  have hcast : Flags.both (leadFlags (j+1) w).a (leadFlags (j+1) w).b =
      portCost (edgeFee v v) (ports (K+2) (j+1) (K+4) (anchors (j+1) w)) := by
    unfold Flags.both leadFlags flags portCost
    rw [hv]
    refine Fintype.sum_equiv (finCongr (ports_length (spec (j+1) w)).symm) _ _ ?_
    intro x
    simp only [bit,decide_eq_true_eq,edgeFee,v,finCongr_apply]
    split_ifs <;> first | norm_num; done | tauto
  have hp := project_ports (edgeFee v v) (spec (j+1) w)
  rw [early_succ_pad,trail_edgeFee (by unfold v; omega) (by unfold v; omega)] at hp
  refine (hcast.le.trans hp).trans ?_
  have hst : decide (stage (K+2) (K+3-j) < j) = true := by
    apply decide_eq_true
    unfold stage
    omega
  have hf := edges_le_filter (p := fun a => decide (stage (K+2) a < j)) hst hst (early (K+2) (j+1) w.val)
  rw [early_filter_le (K+2) j w.val] at hf
  have hres : edges (K+3-j) (K+3-j) (early (K+2) j w.val) = residual (K+2) (j-1) w.val := by
    unfold residual
    rw [show K + 2 - (j - 1) = K + 3 - j by omega, show j - 1 + 1 = j by omega]
  rw [hres] at hf
  exact_mod_cast hf

private lemma lead_both_one_le (ht : t ≤ K) (w : Population K t) :
    Flags.both (leadFlags 2 w).a (leadFlags 2 w).b ≤ 2 * (K + 2 : ℝ) := by
  have hle : Flags.both (leadFlags 2 w).a (leadFlags 2 w).b ≤
      rowTotal 2 w (fun a b => (if a = K + 2 then 1 else 0) + (if b = K + 2 then 1 else 0)) := by
    unfold Flags.both leadFlags flags rowTotal portAt
    refine Finset.sum_le_sum fun x _ => ?_
    have hv : K + 3 + 1 - 2 = K + 2 := by omega
    dsimp only
    rw [hv]
    simp only [bit, decide_eq_true_eq, List.get_eq_getElem, Fin.coe_cast]
    split_ifs <;> norm_num
  exact hle.trans (rowTotal_val_le ht (by omega : K + 2 ≠ K + 4) w)

theorem lead_overlap_mean (ht : t ≤ K) (hj : 0 < j) (hu : 2*(j+1) ≤ K+2) :
    (𝔼 w : Population K t, (lead (j+1) w).overlap) ≤ (8 * exp 2 + 16) / j := by
  have hk : 0 < K := by omega
  refine (expect_le_expect (s:=univ) (fun w _ => lead_overlap_point hj hu (t:=t) w)).trans ?_
  rw [← mul_expect]
  by_cases hj1 : j = 1
  · subst hj1
    have hK2 : 2 ≤ K := by omega
    have hrow : (𝔼 w : Population K t, Flags.both (leadFlags 2 w).a (leadFlags 2 w).b) ≤
        2 * (K + 2 : ℝ) := by
      calc
        (𝔼 w : Population K t, Flags.both (leadFlags 2 w).a (leadFlags 2 w).b)
            ≤ 𝔼 _w : Population K t, (2 * (K + 2 : ℝ)) :=
          expect_le_expect (s:=univ) (fun w _ => lead_both_one_le ht w)
        _ = 2 * (K + 2 : ℝ) := by
          obtain ⟨u⟩ := inhabited_screen hk (by omega : t ≤ K + 1)
          have hne : (univ : Finset (Population K t)).Nonempty := ⟨u, mem_univ u⟩
          exact expect_const hne _
    refine (mul_le_mul_of_nonneg_left hrow (by positivity : 0 ≤ 4 / (K : ℝ))).trans ?_
    have hKpos : (0 : ℝ) < K := by positivity
    have hK2' : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    have hexp : 0 ≤ 8 * exp 2 := by positivity
    simp only [Nat.cast_one, div_one]
    rw [div_mul_eq_mul_div, div_le_iff₀ hKpos]
    nlinarith
  · have hj2 : 2 ≤ j := by omega
    have hrow : (𝔼 w : Population K t, Flags.both (leadFlags (j+1) w).a (leadFlags (j+1) w).b) ≤
        exp 2 * (K / ((j - 1 : ℕ) : ℝ)) := by
      refine (expect_le_expect (s:=univ) (fun w _ => lead_both_le_residual hj2 hu w)).trans ?_
      exact residual_mean (by omega : t ≤ K + 1) (by omega : 0 < j - 1) (by omega : 2*(j-1) < K+2)
    refine (mul_le_mul_of_nonneg_left hrow (by positivity : 0 ≤ 4 / (K : ℝ))).trans ?_
    have hKpos : (0 : ℝ) < K := by positivity
    have hjpos : (0 : ℝ) < j := by positivity
    have hjm1 : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by
      have : 0 < j - 1 := by omega
      positivity
    have hstep : (4 / (K : ℝ)) * (exp 2 * ((K : ℝ) / ((j - 1 : ℕ) : ℝ))) =
        4 * exp 2 / ((j - 1 : ℕ) : ℝ) := by
      calc (4 / (K : ℝ)) * (exp 2 * ((K : ℝ) / ((j - 1 : ℕ) : ℝ)))
          = (4 * exp 2 / ((j - 1 : ℕ) : ℝ)) * ((K : ℝ) / (K : ℝ)) := by ring
        _ = 4 * exp 2 / ((j - 1 : ℕ) : ℝ) := by rw [div_self (ne_of_gt hKpos), mul_one]
    rw [hstep, div_le_div_iff₀ hjm1 hjpos]
    have h2j : (j : ℝ) ≤ 2 * ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (show j ≤ 2 * (j - 1) by omega)
    have hexp : 0 ≤ exp 2 := (exp_pos 2).le
    nlinarith

theorem lead_overlap_sum (hk : 2 ≤ K) (ht : t ≤ K) :
    (∑ i ∈ cuts K, 𝔼 w : Population K t, (lead i w).overlap) ≤
      (8 * exp 2 + 16) * (1 + log K) := by
  exact harmonic_cuts hk (by positivity) (fun _ hj hu => lead_overlap_mean ht hj hu)

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.lead_overlap_mean
#print axioms SlotMatch.Cut.lead_overlap_sum
