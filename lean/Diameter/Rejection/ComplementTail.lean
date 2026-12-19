import Diameter.Rejection.InsertionWalk
import Diameter.Rejection.FilterLabels
import Diameter.Rejection.BinomialLower

namespace Sharpness
open Adjacency Real
noncomputable section

def many (T r : ℕ) (w : List ℕ) := decide (r ≤ hits T w)

lemma indicator_sum (T r : ℕ) (l : List (List Item)) :
    (l.map (fun p => if r ≤ grade T p then (1:ℝ) else 0)).sum =
    ((l.filter (fun p => many T r (p.map Prod.fst))).length:ℝ) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    simp only [many,decide_eq_true_eq,grade]
    split <;> simp [add_comm]

theorem complement_tail {T r : ℕ} {q s : ℝ} {act : ℕ → Bool} {ws : List ℕ}
    (hs : ws.Pairwise (· ≤ ·)) (hq : 0 ≤ q) (hq' : q ≤ 1/2)
    (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hr : r ≤ ws.countP act) (hqr : s*r ≤ q*ws.countP act)
    (h : ∀ i ∈ ws, act i → 2*i < T ∧ q*ws.length + (ws.count i:ℝ) ≤ (ws.count (T-i):ℝ)) :
    (validWords T ws).length * exp (r * log s - 2*q*ws.countP act) ≤
      (((validWords T ws).filter (many T r)).length:ℝ) := by
  have hp : ((mkOrder T ws).map Prod.fst).Perm ws := by
    simpa only [map_fst_zipIdx] using (mkOrder_perm T ws).map Prod.fst
  have he : Enough T q act (mkOrder T ws) := by
    intro x hx ha
    have hh := h x.1 (hp.mem_iff.mp (List.mem_map.mpr ⟨x,hx,rfl⟩)) ha
    have hl := hp.length_eq
    rw [List.length_map] at hl
    rw [hl,hp.count_eq,hp.count_eq]
    exact hh
  let F := fun i : ℕ => if r ≤ i then (1:ℝ) else 0
  have hF : Monotone F := by
    intro i j hij
    unfold F
    split <;> split <;> norm_num
    omega
  have hw := insertion_walk hq (by linarith) he (validOrder_mkOrder T hs) (low_order T hs) hF
  rw [hp.countP_eq] at hw
  change ((validPerms T ws).length:ℝ)*walk q (ws.countP act) F 0 ≤
    ((validPerms T ws).map (fun p => if r ≤ grade T p then (1:ℝ) else 0)).sum at hw
  have hl : (validPerms T ws).length = (validWords T ws).length*multiplicityFact ws :=
    (labelled_count_eq_adjProduct T hs).trans (unlabelled_count_mul_eq_adjProduct T hs).symm
  rw [hl,indicator_sum,filter_labels T hs] at hw
  push_cast at hw
  have ht := walk_term hq (by linarith) (F:=F) (by intro i; unfold F; split <;> norm_num)
    (ws.countP act) r 0
  rw [show F (0+r) = 1 by simp [F],mul_one] at ht
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (multiplicityFact_pos ws) :
    (0:ℝ) < multiplicityFact ws)
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_left ((binomial_lower hq hq' hs0 hs1 hr hqr).trans ht)
    (by positivity)).trans hw

end
end Sharpness
#print axioms Sharpness.complement_tail
