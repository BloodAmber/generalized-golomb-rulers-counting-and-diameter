import Counting.Complements.DrawStep
namespace ComplementPairs
noncomputable section

/-- Bounds for the two transitions suffice even when the draws are dependent. -/
theorem draw_lower {D B N R : ℕ} {u v : ℝ}
    (hb : B ≤ D) (hn : N ≤ D) (hu : 0 ≤ u) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (hit : (D:ℝ)*u ≤ B - (R:ℝ))
    (miss : (B:ℝ) ≤ (D - (N:ℝ))*(1-v)) :
    (N.choose R:ℝ)*u^R*v^N ≤ draw D B N R := by
  suffices ∀ n ≤ N, ∀ r ≤ R, (n.choose r:ℝ)*u^r*v^n ≤ draw D B n r from
    this N le_rfl R le_rfl
  intro n
  induction n with
  | zero =>
    intro _ r _
    cases r <;> simp [draw, ways]
  | succ n ih =>
    intro h r hr
    have hn' : n < D := by omega
    have hd : 0 < (D:ℝ)-n := sub_pos.mpr (by exact_mod_cast hn')
    have hm : ((D:ℝ)-n)*v ≤ (D:ℝ)-n-B+r := by
      have hN : (n:ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr hN) (sub_nonneg.mpr hv1),
        Nat.cast_nonneg (α:=ℝ) r]
    have m := mul_le_mul hm (ih (by omega) r hr) (by positivity)
      ((show 0 ≤ ((D:ℝ)-n)*v by positivity).trans hm)
    apply le_of_mul_le_mul_left _ hd
    rw [draw_step hb hn']
    cases r with
    | zero =>
      simp [pow_succ] at m ⊢
      linarith
    | succ k =>
      have hk : (k:ℝ) ≤ R := by exact_mod_cast (show k ≤ R by omega)
      have ht : ((D:ℝ)-n)*u*v ≤ (B:ℝ)-k := by
        calc
          _ ≤ ((D:ℝ)-n)*u := mul_le_of_le_one_right (by positivity) hv1
          _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hu]
      have t := mul_le_mul ht (ih (by omega) k (by omega)) (by positivity)
        ((show 0 ≤ ((D:ℝ)-n)*u*v by positivity).trans ht)
      rw [if_neg (by omega), Nat.succ_sub_one, Nat.choose_succ_succ, Nat.cast_add,
        pow_succ u, pow_succ v]
      rw [pow_succ u] at m
      linarith only [m,t]

end
end ComplementPairs
#print axioms ComplementPairs.draw_lower