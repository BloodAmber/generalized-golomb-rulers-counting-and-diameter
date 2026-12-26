import Counting.Complements.StableMean
import Foundations.ExactRuler
namespace ComplementPairs.Stage.Threshold
open Adjacency Finset Greedy ExactRuler
noncomputable section

variable {K t j : ℕ}

abbrev gaps (K t : ℕ) := greedyList lmCap (K+1) t

lemma sorted (K t : ℕ) : (gaps K t).Pairwise (· ≤ ·) := by
  unfold gaps
  rw [← stock_list]
  exact inventoryList_sorted _ _

lemma below (w : List ℕ) (a : ℕ) :
    w.countP (fun x => decide (x < a+1)) = w.countP (fun x => decide (x < a)) + w.count a := by
  induction w with
  | nil => simp
  | cons y w ih =>
    simp only [List.countP_cons,List.count_cons,beq_iff_eq,decide_eq_true_eq,ih]
    split_ifs <;> omega

lemma above (w : List ℕ) (a : ℕ) :
    w.countP (fun x => decide (a < x)) = w.countP (fun x => decide (a+1 < x)) + w.count (a+1) := by
  induction w with
  | nil => simp
  | cons y w ih =>
    simp only [List.countP_cons,List.count_cons,beq_iff_eq,decide_eq_true_eq,ih]
    split_ifs <;> omega

lemma stock_count (t : ℕ) (hj : j ≤ K) : (gaps K t).count (j+1) = j := by
  simp [gaps,greedyList_count,greedyCount,hj,lmCap]

theorem rooms (t : ℕ) (hj : j ≤ K) :
    1 + (gaps K t).countP (fun a => decide (K+1-j < a)) =
    (gaps K t).countP (fun a => decide (a < j+1)) + (1+t+j*(K-j+1)) := by
  induction j with
  | zero =>
    have hu : (gaps K t).countP (fun a => decide (K+2 < a)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro a ha
      have hc := List.count_pos_iff.mpr ha
      rw [gaps,greedyList_count,greedyCount] at hc
      split_ifs at hc <;> simp <;> omega
    have hl : (gaps K t).countP (fun a => decide (a < 1)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro a ha
      have := greedyList_pos lmCap (K+1) t a ha
      simp; omega
    rw [Nat.sub_zero,above,hu,hl]
    simp [gaps,greedyList_count,greedyCount,add_comm]
  | succ j ih =>
    rw [above,below,show K+1-(j+1)+1=K+1-j by omega,
      ← Nat.add_assoc,ih (by omega),stock_count t (show j ≤ K by omega),
      show K+1-j = K-j+1 by omega,stock_count t (Nat.sub_le K j)]
    rw [show K-j=K-(j+1)+1 by omega]
    ring

lemma room_eq (t : ℕ) (hj : j ≤ K) :
    room (K+2) (j+1) (gaps K t) = 1+t+j*(K-j+1) := by
  rw [room,show K+2-(j+1)=K+1-j by omega,rooms t hj,Nat.add_sub_cancel_left]

def portion (K t j : ℕ) : ℝ :=
  if 2*j=K then (j:ℝ)*(j-1:ℝ)/((j:ℝ)^2+2*j+t)
  else 2*(j:ℝ)*(K-j:ℝ)/(1+t+K+(j:ℝ)*(K-j:ℝ))

lemma portion_eq (t : ℕ) (hk : 0 < K) (hj : 2*j ≤ K) :
    mean (K+2) (j+1) (room (K+2) (j+1) (gaps K t))
      ((gaps K t).count (K+2-(j+1))) ((gaps K t).count (j+1)) = portion K t j := by
  rw [room_eq t (by omega),show K+2-(j+1)=K-j+1 by omega,
    stock_count t (Nat.sub_le K j),stock_count t (by omega)]
  by_cases h : j = 0
  · simp [mean,portion,h,show 2 ≠ K+2 by omega,Ne.symm hk.ne']
  unfold mean portion
  push_cast [Nat.cast_sub (by omega : j ≤ K)]
  split_ifs with he he' he'
  · subst K
    push_cast
    have hn : 0 < (j:ℝ)^2+2*j+t := by positivity
    rw [show 1+(t:ℝ)+(j:ℝ)*(2*j-j+1)+(2*j-j)-1 = (j:ℝ)^2+2*j+t by ring]
    field_simp
    ring
  · omega
  · omega
  · congr 1 <;> ring

def expected (K t : ℕ) :=
  avg (validWords (K+2) (gaps K t)) (fun l => ((segSums l).count (K+2) : ℝ))

theorem greedy_mean (hk : 0 < K) (hn : 0 < (validWords (K+2) (gaps K t)).length) :
    expected K t = t + ∑ j ∈ range (K/2+1), portion K t j := by
  have hr : ∀ i ∈ Icc 1 ((K+2)/2), 0 < room (K+2) i (gaps K t) := by
    rintro (_|j) hi
    · simp at hi
    have := mem_Icc.mp hi
    rw [room_eq t (by omega)]
    omega
  rw [expected,total_mean (sorted K t) (greedyList_pos _ _ _) hn hr]
  have hc : (gaps K t).count (K+2) = t := by simp [gaps,greedyList_count,greedyCount]
  rw [hc]
  congr 1
  refine sum_bij' (fun i _ => i-1) (fun j _ => j+1) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [mem_range,mem_Icc]
  · intros; omega
  · intros; omega
  · intros; omega
  · intros; omega
  · rintro (_|j) hj
    · omega
    exact portion_eq t hk (by omega)

end
end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.greedy_mean
