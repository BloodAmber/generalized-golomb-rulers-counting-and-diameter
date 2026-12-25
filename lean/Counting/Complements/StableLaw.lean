import Counting.Complements.StableRank
namespace ComplementPairs.Stage.Stable
open Polynomial Finset Adjacency Greedy
noncomputable section

lemma center (R m : ℕ) (z : ℝ) :
    weighted R (m+1) (fun r => z^(m+1-r)) = hyper R m (m+1) z := by
  unfold weighted hyper
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro r hr
  have h : ((1+X : Polynomial ℝ)^R).coeff r = (R.choose r:ℝ) := by
    simpa using binom_linear (1:ℝ) 1 R r
  rw [h,show 1+C z*X = C 1+C z*X by simp,binom_linear,one_pow,mul_one]
  cases r with
  | zero => simp [runs,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
  | succ r =>
    have hp : r ≤ m := by simp at hr; omega
    rw [show m+1-(r+1)=m-r by omega,Nat.choose_symm hp]
    simp [runs,mul_assoc]

def factor (T i : ℕ) (w : List ℕ) (z : ℂ) : ℂ :=
  let R := room T i w
  match w.count (T-i), w.count i with
  | 0,_ => (runPGF T i w 1 1 : ℂ)
  | m+1,n =>
    if 2*i=T then H R m (m+1) z / (R+m).choose (m+1)
    else match n with
    | 0 => (runPGF T i w 1 1 : ℂ)
    | n+1 => numerator R m n z z / (R+m+1).choose (n+1) / (R+m).choose (m+1)

lemma factor_real (T i : ℕ) (w : List ℕ) (z : ℝ) :
    factor T i w z = (runPGF T i w z z : ℂ) := by
  unfold factor
  dsimp only
  cases hb : w.count (T-i) with
  | zero =>
    simp [runPGF,hb,highMean,weighted,slotCoeff,slotPoly]
  | succ m =>
    by_cases he : 2*i=T
    · simp [he,runPGF,hb,highMean,center,real_H,← Nat.add_assoc]
    cases ha : w.count i with
    | zero => simp [runPGF,hb,ha,he,slot_zero]
    | succ n =>
      simp only [he,↓reduceIte,real_numerator,runPGF,hb,ha,highMean,← rank_two]
      simp only [weighted,sum_div,mul_div_assoc,← Nat.add_assoc,Nat.add_sub_cancel]
      push_cast
      simp only [sum_div,mul_div_assoc]

lemma choose_ok {a b : ℕ} (h : (a.choose b : ℂ) ≠ 0) : b ≤ a := by
  by_contra! he
  simp [Nat.choose_eq_zero_of_lt he] at h

lemma factor_nz (T i : ℕ) (w : List ℕ) {z : ℂ} (hz : 0 < z.im)
    (h : factor T i w 1 ≠ 0) : factor T i w z ≠ 0 := by
  unfold factor at *
  dsimp only at *
  generalize w.count (T-i) = B at h ⊢
  generalize w.count i = N at h ⊢
  cases B with
  | zero => assumption
  | succ m =>
    dsimp only at h ⊢
    split_ifs at * with he
    · have hc := (div_ne_zero_iff.mp h).2
      exact div_ne_zero (nz hz (choose_ok hc)) hc
    cases N with
    | zero => assumption
    | succ n =>
      dsimp only at h ⊢
      have hc := (div_ne_zero_iff.mp h).2
      have hd := (div_ne_zero_iff.mp (div_ne_zero_iff.mp h).1).2
      have := choose_ok hc
      have := choose_ok hd
      exact div_ne_zero (div_ne_zero (stable (by omega) (by omega) hz hz) hd) hc

def full (T : ℕ) (w : List ℕ) (z : ℂ) :=
  z ^ w.count T * ∏ i ∈ Icc 1 (T/2), factor T i w z

variable {T : ℕ} {w : List ℕ}
theorem full_real (hs : w.Pairwise (· ≤ ·)) (hp : ∀ y ∈ w, 0 < y)
    (hn : 0 < (validWords T w).length) (z : ℝ) :
    full T w z = (avg (validWords T w) (fun l => z ^ (segSums l).count T) : ℂ) := by
  rw [distance_runs hs hp hn]
  simp [full,factor_real]

theorem full_stable (hs : w.Pairwise (· ≤ ·)) (hp : ∀ y ∈ w, 0 < y)
    (hn : 0 < (validWords T w).length) {z : ℂ} (hz : 0 < z.im) :
    full T w z ≠ 0 := by
  have hu := full_real hs hp hn 1
  have hc (l : List (List ℕ)) : (l.map (fun _ => (1:ℝ))).sum = l.length := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih,add_comm]
  simp only [Complex.ofReal_one,one_pow,avg,hc,
    div_self (Nat.cast_pos.mpr hn : (0:ℝ) < _).ne'] at hu
  simp only [full,one_pow,one_mul] at hu
  refine mul_ne_zero (pow_ne_zero _ (by intro e; simp [e] at hz)) ?_
  apply prod_ne_zero_iff.mpr
  intro i hi
  apply factor_nz _ _ _ hz
  exact prod_ne_zero_iff.mp (show (∏ j ∈ Icc 1 (T/2), factor T j w 1) ≠ 0 by rw [hu]; exact one_ne_zero) i hi

end
end ComplementPairs.Stage.Stable
#print axioms ComplementPairs.Stage.Stable.full_real
#print axioms ComplementPairs.Stage.Stable.full_stable
