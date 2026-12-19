import Diameter.Sublinear.SublinearSingles

noncomputable section
namespace Sublinear.Settings
open Finset RulerWindowTV RulerMixing Real
variable (s : Settings) {m r N : ℕ}

def average (f : (Fin r → s.Letter) → ℝ) :=
  ∑ x, markovPathFromDist s.chain s.π r x * f x

def total (f : (Fin r → s.Letter) → ℝ) (n : ℕ) (w : Fin m → s.Letter) :=
  ∑ j ∈ range n, f (s.readWindow w j r)

def level (f : (Fin r → s.Letter) → ℝ) (N k : ℕ) (x : Fin r → s.Letter) :=
  decide (k < ⌊(N:ℝ)*f x⌋₊)

lemma levels_eq (f : (Fin r → s.Letter) → ℝ) (hf : ∀ x, f x ≤ 1)
    (N : ℕ) (x : Fin r → s.Letter) :
    ∑ k ∈ range N, (if s.level f N k x then (1:ℝ) else 0) = ⌊(N:ℝ)*f x⌋₊ := by
  have h : ⌊(N:ℝ)*f x⌋₊ ≤ N :=
    Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_left (hf x) (Nat.cast_nonneg N (α:=ℝ)))
  have he : (range N).filter (fun k => s.level f N k x = true) =
      range ⌊(N:ℝ)*f x⌋₊ := by
    ext k
    simp only [level,mem_filter,mem_range,decide_eq_true_eq]
    omega
  rw [← sum_filter,he,sum_const,card_range,nsmul_eq_mul,mul_one]

theorem levels_total (f : (Fin r → s.Letter) → ℝ) (hf : ∀ x, f x ≤ 1)
    (N n : ℕ) (w : Fin m → s.Letter) :
    N*s.total f n w ≤ (∑ k ∈ range N, s.score (s.level f N k) (range n) w) + n := by
  unfold total score
  rw [mul_sum,sum_comm]
  have he : (n:ℝ) = ∑ _j ∈ range n, (1:ℝ) := by simp
  rw [he,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [s.levels_eq f hf]
  exact (Nat.lt_floor_add_one _).le

theorem levels_mean (f : (Fin r → s.Letter) → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hf' : ∀ x, f x ≤ 1) (N : ℕ) :
    ∑ k ∈ range N, s.eventMass (s.level f N k) ≤ N*s.average f := by
  let p := markovPathFromDist s.chain s.π r
  have he (k) : s.eventMass (s.level f N k) =
      ∑ x, p x * (if s.level f N k x then 1 else 0) := by
    simp [eventMass,pushforward,p,mul_ite,sum_filter]
  simp_rw [he]
  rw [sum_comm,average,mul_sum]
  apply sum_le_sum
  intro x _
  rw [← mul_sum,s.levels_eq f hf',mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (hf x)))
    ((isProb_markovPathFromDist s.chain s.π_prob r).nonneg x)

end Sublinear.Settings
#print axioms Sublinear.Settings.levels_mean
#print axioms Sublinear.Settings.levels_total
