import Counting.Complements.StableCoefficients

namespace ComplementPairs.Stage.Threshold
open Polynomial Adjacency Finset Greedy Real
noncomputable section

lemma strip {P : Multiset ℝ} (hp : probs P) (t : ℕ) {q : ℝ[X]} (he : pg P = X^t*q) :
    ∃ Q, probs Q ∧ q = pg Q ∧ Q.sum = P.sum-t := by
  induction t generalizing P with
  | zero => exact ⟨P,hp,by simpa using he.symm,by simp⟩
  | succ t ih =>
    have hm : 1 ∈ P := by
      have h := congrArg (Polynomial.eval 0) he
      rw [pg_eval] at h
      simp [gen,Multiset.prod_eq_zero_iff,Multiset.mem_map] at h
      obtain ⟨p,hm,he⟩ := h
      rwa [show (1:ℝ) = p by linarith]
    obtain ⟨Q,rfl⟩ := Multiset.exists_cons_of_mem hm
    have hq : probs Q := fun p h => hp p (by simp [h])
    rw [cons_pg,pow_succ',mul_assoc] at he
    simp only [sub_self,map_zero,map_one,one_mul,zero_add] at he
    obtain ⟨R,hr,he',hs⟩ := ih hq (mul_left_cancel₀ X_ne_zero he)
    exact ⟨R,hr,he',by rw [hs,Multiset.sum_cons,Nat.cast_succ]; ring⟩

def excess (T t : ℕ) (l : List ℕ) := (segSums l).count T - t
def poly (T t : ℕ) (L : List (List ℕ)) : ℝ[X] :=
  C ((L.length:ℝ)⁻¹) * (L.map fun l => (X:ℝ[X]) ^ excess T t l).sum

lemma poly_eval (T t : ℕ) (L : List (List ℕ)) (z : ℝ) :
    (poly T t L).eval z = avg L (fun l => z ^ excess T t l) := by
  have h (M : List (List ℕ)) :
      ((M.map fun l => (X:ℝ[X]) ^ excess T t l).sum).eval z =
        (M.map fun l => z ^ excess T t l).sum := by
    induction M with
    | nil => simp
    | cons a M ih => simp [ih]
  rw [poly,eval_mul,eval_C,h,inv_mul_eq_div,avg]

variable {T : ℕ} {w : List ℕ}
theorem poly_extra (hs : w.Pairwise (· ≤ ·)) (hp : ∀ y ∈ w, 0 < y)
    (hn : 0 < (validWords T w).length) (z : ℝ) :
    (poly T (w.count T) (validWords T w)).eval z = extra T w z := by
  let F := fun (i p q : ℕ) => z ^ (p + if 2*i=T then 0 else q)
  have hS : ∀ i ∈ Icc 1 (T/2), 0 < i ∧ 2*i ≤ T := by
    intro i hi
    rw [mem_Icc] at hi
    omega
  have he : ∀ l ∈ validWords T w, z ^ excess T (w.count T) l =
      ∏ i ∈ Icc 1 (T/2), pairTest T i (F i) l := by
    intro l hl
    obtain ⟨hperm,ha⟩ := (mem_validWords_iff T hs l).mp hl
    rw [excess,distance (fun y hy => hp y (hperm.mem_iff.mp hy)) ha,hperm.count_eq,
      Nat.add_sub_cancel_left,← Finset.prod_pow_eq_pow_sum]
    rfl
  rw [poly_eval,avg,List.map_congr_left he,← avg,evaluate hs hp hn hS F]
  refine prod_congr rfl fun i hi => ?_
  simp only [F,pow_add]
  exact run_value hs hn (hS i hi).1 (hS i hi).2 z z

theorem residual (hs : w.Pairwise (· ≤ ·)) (hp : ∀ y ∈ w, 0 < y)
    (hn : 0 < (validWords T w).length) :
    ∃ Q, probs Q ∧ poly T (w.count T) (validWords T w) = pg Q ∧
      Q.sum = avg (validWords T w) (fun l => ((segSums l).count T:ℝ)) - w.count T := by
  obtain ⟨P,hP,he,hm⟩ := distribution hs hp hn
  rw [hm]
  apply strip (P:=P) (fun p h => ⟨(hP p h).1.le,(hP p h).2⟩)
  apply Polynomial.funext
  intro z
  rw [pg_eval,← he,eval_mul,eval_pow,eval_X,poly_extra hs hp hn]
  exact distance_runs hs hp hn z

end
end ComplementPairs.Stage.Threshold
