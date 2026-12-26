import Counting.Complements.BandTransfer

namespace ComplementPairs.Stage.Threshold
open Adjacency Greedy Finset Real
noncomputable section

open Polynomial

def weightedLaw (L : List (List ℕ)) (n : List ℕ → ℕ) (f : WordTest) : ℝ[X] :=
  C (L.length:ℝ)⁻¹ * (L.map fun w => monomial (n w) (f w)).sum

lemma weighted_eval (L : List (List ℕ)) (n : List ℕ → ℕ) (f : WordTest) (x : ℝ) :
    (weightedLaw L n f).eval x = avg L (fun w => f w * x ^ n w) := by
  unfold weightedLaw avg
  rw [eval_mul,eval_C,inv_mul_eq_div]
  congr 1
  induction L with
  | nil => simp
  | cons w L ih => simp [ih,eval_monomial]

def through (b : ℕ) (q : ℝ[X]) := test (fun k => if k ≤ b then 1 else 0) q

lemma through_law (L : List (List ℕ)) (T t b : ℕ) (f : WordTest) :
    through b (weightedLaw L (excess T t) f) =
    (((passing T (b+t) L).map f).sum / L.length) := by
  unfold through weightedLaw
  rw [scale_test,inv_mul_eq_div]
  congr 1
  induction L with
  | nil => simp [passing]
  | cons a L ih =>
    rw [List.map_cons,List.sum_cons,map_add,mono_test,ih]
    unfold passing excess
    rw [List.filter_cons]
    simp only [decide_eq_true_eq]
    split_ifs <;> first | omega | simp

def localCount (T : ℕ) (l : ℕ → ℕ) (i : ℕ) (w : List ℕ) :=
  colZero T (block T (l i) i (row T w))

lemma cover_count {T : ℕ} (S : Finset ℕ) (l : ℕ → ℕ)
    (cover : ∀ j ≤ T/2, ∃! i, i ∈ S ∧ l i ≤ j ∧ j ≤ i)
    {ws : List ℕ} (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    {w : List ℕ} (hw : w ∈ validWords T ws) (ht : 0 < T) :
    excess T (ws.count T) w = ∑ i ∈ S, localCount T l i w := by
  obtain ⟨he,ha⟩ := (mem_validWords_iff T hs w).mp hw
  have h := row_sum (k:=0) (by omega : 2*0 < T) (fun y hy => hp y (he.mem_iff.mp hy)) ha
  simp only [Nat.add_zero] at h
  unfold localCount colZero
  rw [excess,h,he.count_eq,Nat.add_sub_cancel_left,sum_comm (s:=S)]
  apply sum_congr rfl
  intro j hj
  obtain ⟨i,⟨hi,hl,hu⟩,uniq⟩ := cover j (by rw [mem_range] at hj; omega)
  rw [sum_eq_single_of_mem i hi]
  · unfold block
    rw [if_pos (by omega)]
  · intro a ha hne
    unfold block
    rw [if_neg]
    intro h'
    apply hne
    exact uniq a ⟨ha,by omega,by omega⟩

lemma bias_one_eq {T : ℕ} {ws : List ℕ} (hn : 0 < (validWords T ws).length)
    (f : WordTest) : biased T ws 1 f = avg (validWords T ws) f := by
  simp only [biased,one_pow,one_mul]
  rw [avg_fixed hn (fun _ _ => rfl : ∀ _ ∈ validWords T ws, (1:ℝ) = 1),div_one]

theorem marked_partition {T : ℕ} {ws : List ℕ}
    (ht : 0 < T) (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (hn : 0 < (validWords T ws).length)
    (S : Finset ℕ) (l : ℕ → ℕ) (F : ℕ → ArrayTest)
    (hr : ∀ i ∈ S, l i ≤ i ∧ i ≤ T/2)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i < j → i < l j)
    (cover : ∀ j ≤ T/2, ∃! i, i ∈ S ∧ l i ≤ j ∧ j ≤ i) :
    weightedLaw (validWords T ws) (excess T (ws.count T))
      (fun w => ∏ i ∈ S, localTest T l F i w) =
    ∏ i ∈ S, weightedLaw (validWords T ws) (localCount T l i) (localTest T l F i) := by
  apply Polynomial.funext
  intro x
  rw [weighted_eval,eval_prod]
  let H := fun i A => F i A * x ^ colZero T A
  have h := biased_blocks hs hp hn zero_lt_one S l H hr hd
  simp only [bias_one_eq hn] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply avg_congr
    intro w hw
    rw [cover_count S l cover hs hp hw ht,← prod_pow_eq_pow_sum,← prod_mul_distrib]
    rfl
  · apply prod_congr rfl
    intro i _
    rw [weighted_eval]
    rfl

theorem screened_partition {K t : ℕ} (ht : t ≤ K)
    (S : Finset ℕ) (l : ℕ → ℕ) (F : ℕ → ArrayTest)
    (hr : ∀ i ∈ S, l i ≤ i ∧ i ≤ (K+2)/2)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i < j → i < l j)
    (cover : ∀ j ≤ (K+2)/2, ∃! i, i ∈ S ∧ l i ≤ j ∧ j ≤ i) :
    fraction K t * avg (screened K t) (fun w => ∏ i ∈ S, localTest (K+2) l F i w) =
    through (K+1-t) (∏ i ∈ S, weightedLaw (validWords (K+2) (gaps K t))
      (localCount (K+2) l i) (localTest (K+2) l F i)) := by
  rw [← marked_partition (by omega) (sorted K t) (greedyList_pos _ _ _) (proposals_pos K t)
    S l F hr hd cover,show (gaps K t).count (K+2) = t by simp [gaps,greedyList_count,greedyCount],
    through_law,show K+1-t+t = K+1 by omega,← avg_length]
  unfold fraction screened
  dsimp only
  ring

end
end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.marked_partition
#print axioms ComplementPairs.Stage.Threshold.screened_partition
