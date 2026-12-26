import Counting.Complements.StablePoisson

namespace ComplementPairs.Stage.Threshold
open Polynomial Adjacency Finset Greedy Real
noncomputable section

lemma choose_ratio {M n d : ℕ} (hn : n ≤ M) (hd : n*d+n ≤ M+1) :
    exp (-1) * ((M+d).choose n:ℝ) ≤ M.choose n := by
  by_cases h : n = 0
  · simp [h]
  have hp : 0 < (n:ℝ) := by positivity
  have aux (k : ℕ) (hk : k ≤ n) :
      ((M+d).choose k:ℝ) ≤ exp (1/n:ℝ)^k * M.choose k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he : ((M+d-k:ℕ):ℝ) ≤ exp (1/n:ℝ) * ((M-k:ℕ):ℝ) := by
        have h1 : (n:ℝ)*d ≤ ((M-k:ℕ):ℝ) := by
          exact_mod_cast (show n*d ≤ M-k by omega)
        rw [show M+d-k=M-k+d by omega,Nat.cast_add]
        apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp (1/n:ℝ)) (by positivity))
        rw [add_mul,one_mul,one_div,inv_mul_eq_div]
        linarith [(le_div_iff₀ hp).mpr (show (d:ℝ)*n ≤ ((M-k:ℕ):ℝ) by linarith)]
      apply le_of_mul_le_mul_right _ (show 0 < ((k+1:ℕ):ℝ) by positivity)
      rw [mul_assoc,← Nat.cast_mul,← Nat.cast_mul,Nat.choose_succ_right_eq,
        Nat.choose_succ_right_eq,Nat.cast_mul,Nat.cast_mul,pow_succ]
      apply (mul_le_mul (ih (by omega)) he (by positivity) (by positivity)).trans
      exact le_of_eq (by ring)
  have he := aux n le_rfl
  rw [← exp_nat_mul,mul_one_div,div_self hp.ne'] at he
  apply (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans
  rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]

lemma hyper_zero (a b n : ℕ) : hyper a b n 0 = (a.choose n:ℝ) := by
  simpa [hyper] using binom_linear (1:ℝ) 1 a n

lemma two_ratios {R B j : ℕ} (hb : 0 < B) (hr : 1+j*(B+1) ≤ R) :
    exp (-2) ≤
      ((R.choose j:ℝ) * (R+(B-1)-j).choose B) /
        (R+B).choose j / (R+(B-1)).choose B := by
  have h : j*B+j+1 ≤ R := by nlinarith
  have ha := choose_ratio (M:=R) (d:=B) (n:=j) (by omega) (by omega)
  have hc := choose_ratio (M:=R+(B-1)-j) (d:=j) (n:=B) (by omega)
    (by rw [mul_comm B]; omega)
  rw [Nat.sub_add_cancel (by omega : j ≤ R+(B-1))] at hc
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega : B ≤ R+(B-1)))),
    le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega : j ≤ R+B)))]
  apply le_trans _ (mul_le_mul ha hc (by positivity) (by positivity))
  rw [show (-2:ℝ) = -1 + -1 by norm_num,exp_add]
  exact le_of_eq (by ring)

lemma zero_stage {K j : ℕ} (t : ℕ) (hk : 0 < K) (hj : 2*j ≤ K)
    (hn : 0 < (validWords (K+2) (gaps K t)).length) :
    (if j=0 then 1 else exp (-2)) ≤ runPGF (K+2) (j+1) (gaps K t) 0 0 := by
  have hc : (gaps K t).count (K+2-(j+1)) = K-j := by
    rw [show K+2-(j+1)=K-j+1 by omega,stock_count t (Nat.sub_le K j)]
  have ha := stock_count t (show j ≤ K by omega)
  have hr := room_eq t (show j ≤ K by omega)
  by_cases hz : j=0
  · subst j
    simp only [runPGF,show ¬ 2*(0+1)=K+2 by omega,↓reduceIte,ha,slot_zero,
      Nat.choose_zero_right,Nat.cast_one,div_one,hr]
    simpa using (high (R:=1+t+(0-1)*(K-0)) (by omega) ((gaps K t).count (K+2-(0+1))) 1 0).symm.le
  rw [if_neg hz]
  have hb : 0 < K-j := by omega
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have hr' : 1+j*((m+1)+1) ≤ room (K+2) (j+1) (gaps K t) := by rw [hr,hm]; exact Nat.add_le_add_right (by omega) _
  rw [hm] at hc
  rcases hj.eq_or_lt with he|hl
  · have he' : 2*(j+1) = K+2 := by omega
    simp only [runPGF,he',↓reduceIte,hc,highMean,Stable.center,hyper_zero,
      ← Nat.add_assoc,Nat.add_sub_cancel]
    apply le_trans (exp_le_exp.mpr (by norm_num : (-2:ℝ) ≤ -1))
    have eq : m+1=j := by omega
    have hh : m+1 + (m+1)*m ≤ room (K+2) (j+1) (gaps K t) := by nlinarith
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))]
    exact choose_ratio (n:=m+1) (by omega) (by omega)
  · obtain ⟨n,hn'⟩ := Nat.exists_eq_succ_of_ne_zero hz
    have he' : 2*(j+1) < K+2 := by omega
    change j = n+1 at hn'
    replace ha := ha.trans hn'
    have h := rank_value (sorted K t) hn (by omega : 0 < j+1) he' hc ha 0 0
    rw [← run_value (sorted K t) hn (by omega) he'.le]
    simp only [he'.ne,↓reduceIte]
    rw [h]
    simp only [separated,hyper_zero,zero_mul,add_zero,← hn']
    simpa only [Nat.add_sub_cancel,← Nat.add_assoc] using two_ratios (by omega : 0 < m+1) hr'

def extra (T : ℕ) (w : List ℕ) (x : ℝ) :=
  ∏ i ∈ Icc 1 (T/2), runPGF T i w x x

theorem void_bound {K t : ℕ} (hk : 0 < K)
    (hn : 0 < (validWords (K+2) (gaps K t)).length) :
    exp (-(K:ℝ)) ≤ extra (K+2) (gaps K t) 0 := by
  have he : extra (K+2) (gaps K t) 0 =
      ∏ j ∈ range (K/2+1), runPGF (K+2) (j+1) (gaps K t) 0 0 := by
    unfold extra
    refine prod_bij' (fun i _ => i-1) (fun j _ => j+1) ?_ ?_ ?_ ?_ ?_
    all_goals simp only [mem_range,mem_Icc]
    all_goals intros; first | omega | rw [Nat.sub_add_cancel (by omega)]
  rw [he]
  apply le_trans (b:=∏ j ∈ range (K/2+1), if j=0 then (1:ℝ) else exp (-2))
  · rw [prod_range_succ']
    simp only [Nat.succ_ne_zero,↓reduceIte,prod_const,card_range,mul_one,← exp_nat_mul]
    have hm : ((K/2:ℕ):ℝ)*2 ≤ K := by exact_mod_cast Nat.div_mul_le_self K 2
    exact exp_le_exp.mpr (by linarith)
  · refine prod_le_prod (fun j _ => by split <;> positivity) fun j hj => ?_
    simp at hj
    exact zero_stage t hk (by omega) hn

end
end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.void_bound
