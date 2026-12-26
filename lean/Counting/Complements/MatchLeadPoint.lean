import Counting.Complements.MatchAuxiliary
import Counting.Complements.MatchLeadRows

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs


lemma lead_estimates (ht : t ≤ K) (hi : 0 < i) (hu : 2*(i+1) ≤ K+2) (w : Population K t) :
    let M := lead (i+1) w
    M.mean ≤ 4 ∧ M.crowd ≤ 6/i ∧
    |2-M.mean| ≤ (8+2*((hits (K+2) (i-1) w.val:ℝ)+boundary (K+2) i w.val)+
      4*(hits (K+2) (i+1) w.val:ℝ))/i := by
  let F := leadFlags (i+1) w
  have hw : F.n = 1+t+i*(K+1-i) := by
    change (parts (i+1) w).length = _
    rw [width (by omega) hu,Nat.add_sub_cancel,show K+2-(i+1)=K+1-i by omega]
  have hn : (i:ℝ)*(K+1-i:ℕ) ≤ F.n := by
    rw [hw]
    exact_mod_cast (show i*(K+1-i) ≤ 1+t+i*(K+1-i) by omega)
  have he : (F.n:ℝ) ≤ (i:ℝ)*(K+1-i:ℕ)+3*(K+1-i:ℕ) := by
    rw [hw]
    exact_mod_cast (show 1+t+i*(K+1-i) ≤ i*(K+1-i)+3*(K+1-i) by omega)
  have pos {n : ℕ} (f : Fin n → Bool) : 0 ≤ Flags.size f := by unfold Flags.size; positivity
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hB : (i:ℝ) ≤ (K+1-i:ℕ) := by exact_mod_cast (show i ≤ K+1-i by omega)
  obtain ⟨ha,hb,hr⟩ := lead_row_size hi hu ht w
  obtain ⟨hx,hy,hc⟩ := col_size hi hu w
  have g : F.board.mean ≤ 4 ∧ F.board.crowd ≤ 6/i := by
    rw [F.formulas.1,F.formulas.2.1]
    exact lead_numeric (pos _) (pos _) hi' hB ha hb hx hy hn
  refine ⟨g.1,g.2,?_⟩
  by_cases hh : 2 ≤ i
  · change |2-F.board.mean| ≤ _
    rw [F.formulas.1]
    refine lead_gap (pos _) (pos _) hi' hB ha hb hx hy ?_ hc (by positivity) (by positivity) hn he
    rw [mul_add,← add_assoc]
    exact hr hh
  · have hm : (lead (i+1) w).mean ≤ 4 := g.1
    have hl := lead_nonneg (i:=i+1) w
    have hz : |2-(lead (i+1) w).mean| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
    apply hz.trans
    rw [show i=1 by omega,Nat.cast_one,div_one]
    linarith [Nat.cast_nonneg (α:=ℝ) (hits (K+2) (1-1) w.val),
      Nat.cast_nonneg (α:=ℝ) (boundary (K+2) 1 w.val),
      Nat.cast_nonneg (α:=ℝ) (hits (K+2) (1+1) w.val)]

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.lead_estimates
