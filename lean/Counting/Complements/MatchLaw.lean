import Counting.Complements.MatchOperator

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section
open ComplementPairs.Stage.Threshold RulerInterval.Pairs

def law : List Board → (ℕ → ℝ) → ℝ
  | [], f => f 0
  | B::Bs, f => 𝔼 σ, law Bs (fun k => f (score B.A σ + k))

def rate (Bs : List Board) := (Bs.map Board.mean).sum
def budget (Bs : List Board) := (Bs.map Board.loss).sum

lemma law_const (Bs : List Board) (c : ℝ) : law Bs (fun _ => c) = c := by
  induction Bs with
  | nil => rfl
  | cons B Bs ih => simp [law,ih]

lemma law_add (Bs : List Board) (f g : ℕ → ℝ) :
    law Bs (fun k => f k + g k) = law Bs f + law Bs g := by
  induction Bs generalizing f g with
  | nil => rfl
  | cons B Bs ih =>
    rw [law,law,law,← expect_add_distrib]
    exact expect_congr rfl fun σ _ => ih (fun k => f (score B.A σ+k)) (fun k => g (score B.A σ+k))

lemma law_sub (Bs : List Board) (f g : ℕ → ℝ) :
    law Bs (fun k => f k - g k) = law Bs f - law Bs g := by
  rw [eq_sub_iff_add_eq,← law_add]
  simp

lemma law_mul (Bs : List Board) (a : ℝ) (f : ℕ → ℝ) :
    law Bs (fun k => a * f k) = a * law Bs f := by
  induction Bs generalizing f with
  | nil => rfl
  | cons B Bs ih =>
    rw [law,law,mul_expect]
    exact expect_congr rfl fun σ _ => ih (fun k => f (score B.A σ+k))

lemma law_abs (Bs : List Board) {c : ℝ} {f : ℕ → ℝ} (h : ∀ k, |f k| ≤ c) :
    |law Bs f| ≤ c := by
  induction Bs generalizing f with
  | nil => exact h 0
  | cons B Bs ih =>
    rw [law]
    exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun σ _ => ih fun _ => h _)

theorem sum_bound (Bs : List Board) {f : ℕ → ℝ} {L : ℝ}
    (hl : 0 ≤ L) (hf : ∀ k, |f (k+1)-f k| ≤ L) :
    |law Bs (op (rate Bs) f)| ≤ budget Bs * L := by
  induction Bs generalizing f with
  | nil => simp [law,rate,budget,op]
  | cons B Bs ih =>
    let g := fun n => law Bs (fun k => f (n+k))
    have hg (n : ℕ) : |g (n+1)-g n| ≤ L := by
      unfold g
      rw [← law_sub]
      apply law_abs
      intro k
      rw [show n+1+k=n+k+1 by omega]
      exact hf _
    let h := fun n k => f (n+k)
    have he (a : ℕ) :
        law Bs (fun k => op (rate (B::Bs)) f (a+k)) =
        op B.mean g a + law Bs (op (rate Bs) (h a)) := by
      have hs : rate (B::Bs) = B.mean + rate Bs := by simp [rate]
      change _ = B.mean * law Bs (h (a+1)) - a * law Bs (h a) + _
      rw [← law_mul,← law_mul,← law_sub,← law_add]
      congr 1
      funext k
      simp only [op,hs,h,Nat.cast_add,show a+1+k=a+k+1 by omega, Nat.add_assoc]
      ring
    have hb : budget (B::Bs) = B.loss + budget Bs := by simp [budget]
    simp only [law,he,expect_add_distrib,hb,add_mul]
    refine (abs_add_le _ _).trans (add_le_add (B.board_bound hl hg) ?_)
    refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun σ _ => ih ?_)
    intro k
    unfold h
    rw [← Nat.add_assoc]
    exact hf _

end
end SlotMatch
#print axioms SlotMatch.sum_bound
