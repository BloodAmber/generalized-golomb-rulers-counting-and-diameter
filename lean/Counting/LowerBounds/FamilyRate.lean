import Counting.Interval.IntervalFamily

namespace RulerInterval
open Real Finset Filter
noncomputable section
variable {c δ : ℝ} {f : ℕ → ℕ}

lemma volume_bound {K n : ℕ} (hc : 0 < c) (hk : 3 ≤ (K:ℝ)) (hk' : 3*c ≤ K)
    (hn : (n:ℝ) ≤ c*((K:ℝ)+1)^3/3) :
    (n:ℝ)*(n+1)*K ≤ exp (10*log K) := by
  have hsize : (n:ℝ) ≤ (K:ℝ)^4 := by
    have hh := pow_le_pow_left₀ (show 0 ≤ (K:ℝ)+1 by positivity)
      (show (K:ℝ)+1 ≤ 2*K by linarith) 3
    linarith [mul_le_mul_of_nonneg_left hh hc.le,
      mul_le_mul_of_nonneg_right hk' (pow_nonneg (Nat.cast_nonneg (α:=ℝ) K) 3),
      show 0 ≤ c*(K:ℝ)^3 by positivity]
  have hp : 0 < (K:ℝ) := by linarith
  rw [show exp (10*log K) = (K:ℝ)^10 by
    simpa [exp_log hp] using exp_nat_mul (log (K:ℝ)) 10]
  calc
    _ ≤ (K:ℝ)^4*(2*(K:ℝ)^4)*K := by
      have hv := one_le_pow₀ (n:=4) (show 1 ≤ (K:ℝ) by linarith)
      gcongr
      linarith
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hk (pow_nonneg hp.le 9),
      pow_nonneg hp.le 9]

theorem family_rate (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c)
    (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (S : Finset (Finset ℕ)), S ⊆ sets n f →
      (∀ A ∈ S, A.Nonempty) → ∀ (F : List ℕ → ℕ → ℝ), (∀ g x, |F g x| ≤ 1) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1/4 →
      (∀ A ∈ S, 5*c*δ*(layer c n:ℝ)^2 ≤
        t*innovation (layer c n) F (revWord A) - gaps A*(8*t^2+2*δ)) →
      (S.card:ℝ) ≤ (sets n f).card*exp (-(c*δ)*(layer c n:ℝ)^2) := by
  obtain ⟨B,α,hb,hα,_,hf⟩ := envelope hc hu
  have he := mul_pos hc hd
  have hh := layer_limit hc
  filter_upwards [linear_count hc hl hu he,hh.eventually (eventually_ready hd hd'),
    hh.eventually (error_small (c:=c) (A:=B) hα he),
    (tendsto_natCast_atTop_atTop.comp hh).eventually
      (eventually_ge_atTop (max (max 3 (3*c)) (3/δ^2)))] with n hm hr herr hk
  intro S hs hn F hF t ht ht' hbad
  let K := layer c n
  change max (max 3 (3*c)) (3/δ^2) ≤ (K:ℝ) at hk
  obtain ⟨hk1,hk2⟩ := max_le_iff.mp hk
  obtain ⟨hk3,hk4⟩ := max_le_iff.mp hk1
  rw [div_le_iff₀' (by positivity : 0 < δ^2)] at hk2
  have hx := (layer_bracket hc n).2
  apply (family_count hr hk2 hF ht ht' S hs hn hbad).trans
  apply le_trans (mul_le_mul_of_nonneg_right (volume_bound hc hk3 hk4 hx) (exp_pos _).le)
  have hp : 0 < ((sets n f).card:ℝ) := by
    classical
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨∅,by simp [sets,Marks.sorted,Marks.differences]⟩)
  rw [← exp_log hp,← exp_add,← exp_add,exp_le_exp]
  have hh' := hr.cost_bound hc.le (by positivity) (hf _) hk3 hx
  linarith [(abs_le.mp hm).1]

end
end RulerInterval
#print axioms RulerInterval.family_rate
