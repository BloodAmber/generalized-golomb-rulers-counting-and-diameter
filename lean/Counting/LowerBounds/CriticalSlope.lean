import Counting.LowerBounds.CriticalPressure

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers.Scale MarkTilt Deletion
open scoped Topology
variable {K n j : ℕ} {f : ℕ → ℕ} {c d r s t u v : ℝ}

def meanMarks (f : ℕ → ℕ) (c : ℝ) (n : ℕ) :=
  (∑ A ∈ sets n f, activity c (layer 1 n)^A.card * (A.card:ℝ))/partition f c n

def slope (f : ℕ → ℕ) (c : ℝ) (n : ℕ) :=
  (meanMarks f c n-(layer 1 n:ℝ)^2/2)*log (layer 1 n)/size (layer 1 n)

lemma support_log (f : ℕ → ℕ) (c t : ℝ) (n : ℕ) :
    (t-c)*log (layer 1 n)*meanMarks f c n ≤ log (partition f t n)-log (partition f c n) := by
  let L := log (layer 1 n)
  let a := (t-c)*L
  let b := log (partition f t n)-log (partition f c n)
  let w := fun A : Finset ℕ => activity c (layer 1 n)^A.card
  have h : (∑ A ∈ sets n f, (a*(w A*A.card)+(1-b)*w A)) ≤
      (∑ A ∈ sets n f, activity t (layer 1 n)^A.card*exp (-b)) := by
    refine sum_le_sum fun A _ => ?_
    calc
      _ = (a*A.card-b+1)*w A := by ring
      _ ≤ exp (a*A.card-b)*w A := mul_le_mul_of_nonneg_right (add_one_le_exp _) (by
        unfold w activity; positivity)
      _ = _ := by
        unfold w activity a L
        rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add]
        congr 1
        ring
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_mul] at h
  change a*_+(1-b)*partition f c n ≤ partition f t n*exp (-b) at h
  have he : partition f t n*exp (-b) = partition f c n := by
    unfold b
    rw [neg_sub,exp_sub,exp_log (partition_pos f c n),exp_log (partition_pos f t n),
      mul_div_cancel₀ _ (partition_pos f t n).ne']
  rw [he] at h
  unfold meanMarks
  rw [← mul_div_assoc,div_le_iff₀ (partition_pos f c n)]
  unfold w a L b at h
  linarith only [h]

lemma support (f : ℕ → ℕ) (c t : ℝ) (n : ℕ) (hp : 0 < size (layer 1 n)) :
    (t-c)*slope f c n ≤ pressure f t n-pressure f c n := by
  unfold slope pressure
  rw [← sub_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hp.le
  unfold centerCost
  linarith only [support_log f c t n]

end RulerInterval.Critical
#print axioms RulerInterval.Critical.support
