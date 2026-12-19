import Probability.Windows.ContinuousWindow

noncomputable section
open Classical Finset RulerWindowTV RulerMixing Rounding Real RulerEntropy
namespace LMScale

lemma integrate_map {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (g : A → B) (p : A → ℝ) (f : B → ℝ) :
    ∑ y, pushforward g p y * f y = ∑ x, p x * f (g x) := by
  rw [← sum_pushforward g (fun x => p x * f (g x))]
  refine sum_congr rfl fun y _ => ?_
  unfold pushforward
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by simp only [(mem_filter.mp hx).2]

lemma test_bound {A : Type} [Fintype A] (p q f : A → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (∑ x, p x*f x) - (∑ x, q x*f x) ≤ 2*tv p q := by
  rw [← sum_sub_distrib,tv,← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
  refine sum_le_sum fun x _ => ?_
  rw [← sub_mul]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hf x))

variable {A : Type} [Fintype A] [DecidableEq A] {m r : ℕ}
abbrev Test (m r : ℕ) (A : Type) := Fin (m-r+1) × (Fin r → A) → ℝ

def empirical (hr : r ≤ m) (f : Test m r A) (x : Fin m → A) :=
  ∑ i : Fin (m-r+1), (1:ℝ)/((m-r+1:ℕ):ℝ) * f (i,windowSlice i.val r (by omega) x)

lemma integrate_window (hr : r ≤ m) (μ : (Fin m → A) → ℝ) (f : Test m r A) :
    ∑ z, jointRandWindow hr μ z * f z = ∑ x, μ x * empirical hr f x := by
  rw [Fintype.sum_prod_type]
  simp only [empirical,mul_sum]
  rw [sum_comm (f:=fun x i => μ x * ((1:ℝ)/((m-r+1:ℕ):ℝ) *
    f (i,windowSlice i.val r (by omega) x)))]
  refine sum_congr rfl fun i _ => ?_
  unfold jointRandWindow windowMarginal
  simp only [mul_assoc,← mul_sum]
  have he := integrate_map (windowSlice i.val r (by omega)) μ (fun w => f (i,w))
  rw [he,mul_sum]
  exact sum_congr rfl fun x _ => by ring

lemma strict_avg {B : Type} [Fintype B] (p : B → ℝ) (hp : IsProb p)
    (f : B → ℝ) (a : ℝ) (h : ∀ x, 0 < p x → a < f x) :
    a < ∑ x, p x * f x := by
  have he : ∑ x, p x*a = a := by rw [← sum_mul,hp.sum_eq_one,one_mul]
  refine he ▸ ?_
  have hex : ∃ x, 0 < p x := by
    by_contra! hn
    have := sum_nonpos (s:=univ) fun x _ => hn x
    rw [hp.sum_eq_one] at this
    norm_num at this
  obtain ⟨x,hx⟩ := hex
  refine sum_lt_sum (fun y _ => ?_) ⟨x,mem_univ _,mul_lt_mul_of_pos_left (h x hx) hx⟩
  rcases (hp.nonneg y).eq_or_lt with hy | hy
  · simp [← hy]
  · exact mul_le_mul_of_nonneg_left (h y hy).le hy.le

#print axioms strict_avg
#print axioms integrate_window
end LMScale
