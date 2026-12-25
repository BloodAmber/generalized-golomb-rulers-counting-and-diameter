import Counting.Complements.StableHyper
namespace ComplementPairs.Stage.Stable
open Polynomial
noncomputable section
variable {a b k R m n : ℕ} {z u v : ℂ}

lemma nz (hz : 0 < z.im) (hk : k ≤ a+b) : H a b k z ≠ 0 := by
  cases k with
  | zero => simp
  | succ k => exact (sector a b k hz hk).2.1

lemma beyond (hk : a+b < k) : H a b k z = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  refine lt_of_le_of_lt (natDegree_mul_le.trans ?_) hk
  apply Nat.add_le_add
  · exact natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left a (show natDegree (1 + X : ℂ[X]) ≤ 1 by apply natDegree_add_le_of_degree_le <;> simp))
  · exact natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left b (show natDegree (1 + C z * X : ℂ[X]) ≤ 1 by exact (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))))

lemma replacement (hz : 0 < z.im) (hk : k ≤ a+b) :
    0 < det (H (a+1) b (k+1) z) (H a (b+1) (k+1) z) := by
  rw [left,right]
  have hn := nz hz hk
  have hg : good z (H a b k z) (H a b (k+1) z) := by
    rcases hk.eq_or_lt with h|h
    · rw [beyond (show a+b < k+1 by omega)]
      simp [good,det]
    · exact (sector a b k hz h).1
  obtain ⟨h1,h2⟩ := hg
  have hp := pos_det hz hn
  generalize H a b k z = x, H a b (k+1) z = y at *
  rw [show det (y+x) (y+z*x) = det x y + det y (z*x) + det x (z*x) by simp [det]; ring]
  exact add_pos_of_nonneg_of_pos (add_nonneg h1 h2) hp

lemma no_cancel {x y p q : ℂ} (h : 0 < det x y) (g : 0 < det p q) :
    x*q + y*p ≠ 0 := by
  intro he
  have hx : x ≠ 0 := by intro e; simp [e,det] at h
  have hp : p ≠ 0 := by intro e; simp [e,det] at g
  have h1 := congrArg (det (x*p)) he
  rw [show det (x*p) (x*q+y*p) = det (x*p) (x*q) + det (p*x) (p*y) by simp [det]; ring,
    det_mul,det_mul,show det (x*p) 0 = 0 by simp [det]] at h1
  exact (add_pos (mul_pos (Complex.normSq_pos.mpr hx) g)
    (mul_pos (Complex.normSq_pos.mpr hp) h)).ne h1.symm

def term (R m k : ℕ) (u v : ℂ) :=
  H R m k u * H (R+m-k) k (m+1) v

def numerator (R m n : ℕ) (u v : ℂ) :=
  term R m (n+1) u v + u * term R m n u v

theorem stable (hr : 0 < R) (hn : n ≤ R+m) (hu : 0 < u.im) (hv : 0 < v.im) :
    numerator R m n u v ≠ 0 := by
  unfold numerator term
  rw [← mul_assoc u]
  rcases hn.eq_or_lt with he|hl
  · rw [beyond (show R+m < n+1 by omega),zero_mul,zero_add]
    exact mul_ne_zero (mul_ne_zero (by intro h; simp [h] at hu) (nz hu hn))
      (nz hv (by omega))
  · apply no_cancel ((sector R m n hu hl).2.2.1 hr)
    rw [show R+m-n = R+m-(n+1)+1 by omega]
    exact replacement hv (by omega)

theorem real_numerator (R m n : ℕ) (u v : ℝ) :
    numerator R m n u v =
      ((separated R m (n+1) u v + u * separated R m n u v : ℝ) : ℂ) := by
  simp [numerator,term,real_H,separated]

open scoped ComplexConjugate

lemma conj_H (a b k : ℕ) (z : ℂ) :
    conj (H a b k z) = H a b k (conj z) := by
  unfold H
  rw [← coeff_map]
  simp

theorem diagonal_real (hr : 0 < R) (hn : n ≤ R+m)
    (h : numerator R m n z z = 0) : z.im = 0 := by
  rcases lt_trichotomy z.im 0 with hl|he|hg
  · have hx := congrArg (fun w : ℂ => conj w) h
    simp only [numerator,term,map_add,map_mul,conj_H,map_zero] at hx
    have hc : 0 < (conj z).im := by simp [hl]
    exact (stable hr hn hc hc hx).elim
  · exact he
  · exact (stable hr hn hg hg h).elim

end
end ComplementPairs.Stage.Stable
#print axioms ComplementPairs.Stage.Stable.stable
#print axioms ComplementPairs.Stage.Stable.real_numerator
#print axioms ComplementPairs.Stage.Stable.diagonal_real
