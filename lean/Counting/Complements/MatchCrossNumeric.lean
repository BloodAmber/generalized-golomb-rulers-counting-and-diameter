import Counting.Complements.MatchClose

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs


lemma mixed_numeric {R C N k j : ℝ} (hk : 2 ≤ k) (hj : 2 ≤ j)
    (hn : (j-1)*k ≤ 2*N) (hr : R ≤ 4*(k+2)) (hc : C ≤ k+2) (hp : 0 ≤ C) :
    R*C/N ≤ 64*(k/j) := by
  have hk' : 0 < k := by linarith
  have hj' : 0 < j := by linarith
  have hN : 0 < N := by nlinarith
  have he := mul_le_mul hr hc hp (by positivity)
  rw [← mul_div_assoc,div_le_div_iff₀ hN hj']
  have h1 : R*C ≤ 16*k^2 := by nlinarith [sq_nonneg (k-2)]
  have h2 : j*k ≤ 4*N := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h1 hj'.le,mul_le_mul_of_nonneg_left h2 hk'.le]

def central (K j : ℕ) : ℝ := if 2*j=K+2 then 1 else 0

lemma tax_numeric {D E R S M N k j z : ℝ} (hk : 2 ≤ k) (hj : 1 ≤ j)
    (hu : 2*j ≤ k) (hn : j*k ≤ 2*N) (hd : 0 ≤ D) (he : E ≤ j+1)
    (hr : R ≤ 4*(k+2)) (hs : S ≤ 4*(j+1)+z*N) (hm : 0 ≤ M) (hb : M ≤ 2)
    (hz : 0 ≤ z) :
    D*E/N + M*(R/N+S/N) ≤ 4/k*D + 48/j + 2*z := by
  have hk' : 0 < k := by linarith
  have hj' : 0 < j := by linarith
  have hN : 0 < N := by nlinarith
  have he' : D*E/N ≤ 4/k*D := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hN hk']
    have : E*k ≤ 4*N := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hd]
  have ha : R/N+S/N ≤ 24/j + z := by
    rw [← add_div,← sub_le_iff_le_add,div_sub' hN.ne',mul_comm N z,div_le_div_iff₀ hN hj']
    nlinarith [mul_le_mul_of_nonneg_right (show R+S-z*N ≤ 12*k by linarith) hj'.le]
  have := mul_le_mul_of_nonneg_left ha hm
  have := this.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  rw [show 48/j = 2*(24/j) by ring]
  linarith

lemma mean_two (hi : 0 < i) (hu : 2*(i+1) ≤ K+2) (w : Population K t) :
    (matrix (i+1) w).mean ≤ 2 := by
  let F := labels (i+1) w
  have hn : (i:ℝ)*(K+1-i:ℕ) ≤ F.n := by
    change _ ≤ ((parts (i+1) w).length:ℝ)
    rw [width (by omega) hu,Nat.add_sub_cancel,show K+2-(i+1)=K+1-i by omega]
    exact_mod_cast (show i*(K+1-i) ≤ 1+t+i*(K+1-i) by omega)
  have hp : 0 < K+1-i := by omega
  have hN : 0 < (F.n:ℝ) := lt_of_lt_of_le (by positivity) hn
  have pos {n : ℕ} (f : Fin n → Bool) : 0 ≤ Flags.size f := by unfold Flags.size; positivity
  change F.board.mean ≤ _
  rw [F.formulas.1,div_le_iff₀ hN]
  obtain ⟨ha,hb,_⟩ := row_size hi hu w
  obtain ⟨hx,hy,_⟩ := col_size hi hu w
  dsimp [F] at *
  nlinarith [mul_le_mul ha hx (pos _) (by positivity),mul_le_mul hb hy (pos _) (by positivity)]

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.mixed_numeric
#print axioms SlotMatch.Cut.tax_numeric
#print axioms SlotMatch.Cut.mean_two
