import Probability.Pairs.PairHistory
import Counting.Interval.IntervalFamily

noncomputable section
namespace RulerInterval.Pairs
open Finset RulerMixing Greedy
variable {K : ℕ} {f : ℕ → ℕ} {u : ℕ → ℝ}

def observed (K : ℕ) (u : ℕ → ℝ) (g : List ℕ) :=
  ∑ y : Fin (K+1), ∑ z ∈ refNeighbors K y, u (hits y g z)

def baseline (K : ℕ) (f : ℕ → ℕ) (u : ℕ → ℝ) :=
  ∑ y : Fin (K+1), (refDeg K y:ℝ)*predict (refDeg K y) u (f (y.val+1)) 0

def unused (K : ℕ) (f : ℕ → ℕ) (g : List ℕ) :=
  ∑ y : Fin (K+1), ((f (y.val+1):ℝ) - visits y g)

lemma forecast_error (hu : ∀ k, u k ∈ Set.Icc (0:ℝ) 1)
    {d : ℕ} (hd : 0 < d) (m k : ℕ) :
    |u k - predict d u m k| ≤ (m:ℝ)/d := by
  induction m with
  | zero => simp [predict]
  | succ m ih =>
    have h1 := bounded hu hd m (k+1)
    have h2 := bounded hu hd m k
    have h3 : |predict d u m (k+1) - predict d u m k| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
    rw [predict,← sub_sub,Nat.cast_succ,add_div]
    apply (abs_sub _ _).trans
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)]
    exact add_le_add ih (div_le_div_of_nonneg_right h3 (by positivity))

lemma approx (hu : ∀ k, u k ∈ Set.Icc (0:ℝ) 1)
    (g : List ℕ) (h : ∀ y : Fin (K+1), visits y g ≤ f (y.val+1)) :
    |observed K u g - baseline K f u| ≤
      unused K f g + |innovation K (strategy K f u) g| := by
  have h0 : baseline K f u = ∑ y : Fin (K+1), value f u y [] := by
    simp [baseline,value,rowSum,hits,visits,refDeg]
  rw [h0,← ledger u g h]
  apply (abs_sub_le _ (∑ y : Fin (K+1), value f u y g) _).trans
  apply add_le_add_right
  rw [observed,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro y _
  rw [value,rowSum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun z _ =>
    forecast_error hu (refDeg_pos K y) (f (y.val+1)-visits y g) (hits y g z))).trans ?_)
  rw [sum_const,nsmul_eq_mul,Nat.cast_sub (h y)]
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (refDeg_pos K y)
  change (refDeg K y:ℝ)*_ ≤ _
  rw [mul_div_cancel₀ _ hp.ne']

lemma visits_bound {n : ℕ} {A : Finset ℕ} (ha : A ∈ sets n f) (hne : A.Nonempty)
    (y : Fin (K+1)) : visits y (revWord A) ≤ f (y.val+1) := by
  have hh := (word_valid ha hne).2.2.2 (y.val+1)
  refine le_trans ?_ ((count_le_count_segSums _ _).trans hh)
  unfold visits
  cases revWord A with
  | nil => simp
  | cons a g => simp [List.count_cons]

end RulerInterval.Pairs
#print axioms RulerInterval.Pairs.approx
#print axioms RulerInterval.Pairs.visits_bound
