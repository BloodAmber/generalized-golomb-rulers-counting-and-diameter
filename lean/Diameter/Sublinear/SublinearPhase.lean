import Diameter.Sublinear.SublinearSnoc

noncomputable section
namespace Sublinear.Settings
open Finset RulerWindowTV Real
variable (s : Settings) {n d : ℕ} {u : ℝ}

def phase (d : ℕ) (u : ℝ) : (n : ℕ) → (Fin (n+2) → s.Letter) → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | n+2, w => phase d u n (s.prev (s.prev w)) +
      s.increment d u (s.prev (s.prev w)) (s.finalLetter (s.prev w)) (s.finalLetter w)

lemma phase_step (hd : 2*s.K < d) (hu : 0 ≤ u) (x : Fin (n+2) → s.Letter) :
    ∑ i : s.Letter, ∑ k : s.Letter,
      markovPathDist s.chain (n+4) (Fin.snoc (Fin.snoc x i) k) *
      exp (s.phase d u (n+2) (Fin.snoc (Fin.snoc x i) k)) ≤
    markovPathDist s.chain (n+2) x * exp (s.phase d u n x) := by
  simp only [phase,prev_snoc,final_snoc,path_snoc,exp_add]
  by_cases hx : markovPathDist s.chain (n+2) x = 0
  · simp [hx]
  have h := (isProb_markovPathDist s.chain (n+2)).nonneg x
  have hi := mul_le_mul_of_nonneg_left (s.increment_bound hd hu x hx)
    (mul_nonneg h (exp_pos (s.phase d u n x)).le)
  rw [mul_one] at hi
  refine le_trans (le_of_eq ?_) hi
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  ring

theorem phase_bound (hd : 2*s.K < d) (hu : 0 ≤ u) (n : ℕ) :
    ∑ w, markovPathDist s.chain (n+2) w * exp (s.phase d u n w) ≤ 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [phase,(isProb_markovPathDist s.chain 2).sum_eq_one]
  | one => simp [phase,(isProb_markovPathDist s.chain 3).sum_eq_one]
  | more n ih _ =>
    let f (w : Fin (n+4) → s.Letter) :=
      markovPathDist s.chain (n+4) w * exp (s.phase d u (n+2) w)
    change ∑ w, f w ≤ 1
    rw [s.sum_last f, s.sum_last (fun x => ∑ k : s.Letter, f (Fin.snoc x k))]
    exact le_trans (sum_le_sum fun x _ => s.phase_step hd hu x) ih

theorem prev_bound (hd : 2*s.K < d) (hu : 0 ≤ u) (n : ℕ) :
    ∑ w : Fin (n+3) → s.Letter, markovPathDist s.chain (n+3) w *
      exp (s.phase d u n (s.prev w)) ≤ 1 := by
  rw [s.sum_last (n:=n+2)]
  refine le_trans (le_of_eq ?_) (s.phase_bound hd hu n)
  refine sum_congr rfl fun x _ => ?_
  simp only [prev_snoc,path_snoc,← sum_mul,← mul_sum,(s.P_prob _).sum_eq_one,mul_one]

end Sublinear.Settings
#print axioms Sublinear.Settings.phase_bound
#print axioms Sublinear.Settings.prev_bound
