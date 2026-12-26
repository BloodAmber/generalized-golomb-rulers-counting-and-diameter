import Counting.Complements.SteinTest
namespace ComplementPairs.Stage.Threshold
open Polynomial Adjacency Finset Greedy Real RulerInterval.Pairs
noncomputable section


def tilt (z p : ℝ) := p*z / (1-p+p*z)
def tilted (z : ℝ) (P : Multiset ℝ) := P.map (tilt z)
def angle (z : ℝ) (b k : ℕ) := if k ≤ b then z^(b-k) else 0
def tail (m z : ℝ) (b : ℕ) := ∑ k ∈ range (b+1), angle z b k * poisson m k
variable {z : ℝ} {P : Multiset ℝ}

lemma denom (hz : 0 < z) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) : 0 < 1-p+p*z := by
  rcases hp.1.eq_or_lt with h|h
  · simp [← h]
  · exact add_pos_of_nonneg_of_pos (by linarith [hp.2]) (by positivity)

lemma tilt_ok (hz : 0 < z) (hp : probs P) : probs (tilted z P) := by
  intro q hq
  obtain ⟨p,hm,rfl⟩ := Multiset.mem_map.mp hq
  have hd := denom hz (hp p hm)
  exact ⟨div_nonneg (mul_nonneg (hp p hm).1 hz.le) hd.le,
    (div_le_one hd).mpr (by linarith [(hp p hm).2])⟩

lemma gen_pos (hz : 0 < z) (hp : probs P) : 0 < gen P z := by
  induction P using Multiset.induction_on with
  | empty => simp [gen]
  | @cons p P ih =>
    rw [show gen (p ::ₘ P) z = (1-p+p*z)*gen P z by simp [gen]]
    exact mul_pos (denom hz (hp p (by simp))) (ih (fun q hq => hp q (by simp [hq])))

lemma tilt_id (hz : 0 < z) (hp : probs P) (x : ℝ) :
    gen P (z*x) = gen P z * gen (tilted z P) x := by
  induction P using Multiset.induction_on with
  | empty => simp [gen,tilted]
  | @cons p P ih =>
    have hd := denom hz (hp p (by simp))
    have h := ih (fun q hq => hp q (by simp [hq]))
    simp only [gen,tilted,Multiset.map_cons,Multiset.prod_cons] at h ⊢
    rw [h]
    unfold tilt at *
    field_simp
    ring

lemma tilt_poly (hz : 0 < z) (hp : probs P) :
    (pg P).comp (C z * X) = C (gen P z) * pg (tilted z P) := by
  apply Polynomial.funext
  intro x
  rw [eval_comp,eval_mul,eval_mul,eval_C,eval_X,eval_C,pg_eval,pg_eval,tilt_id hz hp]

lemma tail_sum (m z : ℝ) (b : ℕ) :
    HasSum (fun k => angle z b k * poisson m k) (tail m z b) := by
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  simp [angle,show ¬ i ≤ b by simp at hi; omega]

lemma tail_stein (hz : 0 < z) (hu : z ≤ 1) (hp : probs P) (b : ℕ)
    (hm : 0 < (tilted z P).sum) :
    |test (angle z b) (pg (tilted z P)) - tail (tilted z P).sum z b| ≤
      squares (tilted z P)*(2/(tilted z P).sum) := by
  refine stein (tilt_ok hz hp) hm ?_ (tail_sum _ _ _)
  intro k
  unfold angle
  split
  · exact ⟨by positivity,pow_le_one₀ hz.le hu⟩
  · norm_num

lemma sum_angle (T t b : ℕ) (L : List (List ℕ)) (z : ℝ) :
    test (angle z b) (((L.map fun l => (X:ℝ[X])^excess T t l).sum).comp (C z * X)) =
      ((passing T (b+t) L).length:ℝ)*z^b := by
  induction L with
  | nil => simp [passing]
  | cons l L ih =>
    rw [List.map_cons,List.sum_cons,add_comp,map_add,ih,pow_comp,X_comp,mul_pow,← map_pow,
      C_mul_X_pow_eq_monomial,mono_test]
    unfold passing angle excess
    rw [List.filter_cons]
    split_ifs with h1 h2 <;> simp only [decide_eq_true_eq,List.length_cons,Nat.cast_add,
      Nat.cast_one] at * <;> first | omega | (rw [← pow_add,Nat.add_sub_of_le h1]; ring) | ring

lemma actual (T t b : ℕ) (L : List (List ℕ)) (hz : 0 < z) (hp : probs P)
    (he : poly T t L = pg P) :
    ((passing T (b+t) L).length:ℝ)/L.length*z^b =
      gen P z * test (angle z b) (pg (tilted z P)) := by
  rw [← scale_test,← tilt_poly hz hp,← he,poly,mul_comp,C_comp,scale_test,sum_angle]
  ring

def slope (q : ℝ[X]) (z : ℝ) := z*(derivative q).eval z / q.eval z

lemma slope_eq (hz : 0 < z) (hp : probs P) : slope (pg P) z = (tilted z P).sum := by
  have he := congrArg (fun q : ℝ[X] => (derivative q).eval 1) (tilt_poly hz hp)
  have hd (Q : Multiset ℝ) : (derivative (pg Q)).eval 1 = Q.sum := by
    induction Q using Multiset.induction_on with
    | empty => simp [pg]
    | @cons p Q ih =>
      rw [cons_pg,derivative_mul,eval_add,eval_mul,eval_mul,ih,pg_eval,gen_one]
      simp [derivative_add,derivative_C,derivative_mul,derivative_X]
  dsimp only at he
  rw [derivative_comp,eval_mul,eval_comp,derivative_mul,derivative_C,derivative_X,
      derivative_mul,derivative_C] at he
  simp [hd] at he
  rw [slope,pg_eval,div_eq_iff (gen_pos hz hp).ne']
  linarith

end
end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.tail_stein
#print axioms ComplementPairs.Stage.Threshold.actual
#print axioms ComplementPairs.Stage.Threshold.slope_eq
