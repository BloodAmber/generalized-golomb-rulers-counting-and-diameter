import Counting.Complements.MatchOverlap

namespace SlotMatch.Cut
open Real Finset ComplementPairs.Stage.Threshold RulerInterval.Pairs
open scoped BigOperators
noncomputable section

lemma pois_deviation {m : ℝ} (hm : 1 ≤ m) (N : ℕ) :
    (∑ k ∈ range N, |m-(k:ℝ)| * poisson m k) ≤ 2 * Real.sqrt m := by
  have hm0 : 0 ≤ m := by linarith
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0
  have hp : ∀ k : ℕ, 0 ≤ poisson m k := fun k => by unfold poisson; positivity
  have h0 : HasSum (fun k : ℕ => poisson m k) 1 := poisson_sum m
  have h1 : HasSum (fun k : ℕ => (k:ℝ) * poisson m k) m := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [pois_step]
    simpa using h0.mul_left m
  have h2 : HasSum (fun k : ℕ => (k:ℝ)^2 * poisson m k) (m^2 + m) := by
    rw [← hasSum_nat_add_iff' 1]
    have hstep : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ)^2 * poisson m (k + 1) =
        m * ((k : ℝ) * poisson m k) + m * poisson m k := by
      intro k
      calc ((k + 1 : ℕ) : ℝ)^2 * poisson m (k + 1)
          = ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * poisson m (k + 1)) := by ring
        _ = ((k + 1 : ℕ) : ℝ) * (m * poisson m k) := by rw [pois_step]
        _ = m * ((k : ℝ) * poisson m k) + m * poisson m k := by push_cast; ring
    simp only [hstep]
    have hadd := (h1.mul_left m).add (h0.mul_left m)
    simpa [pow_two] using hadd
  have hvar : HasSum (fun k : ℕ => (m - (k:ℝ))^2 * poisson m k) m := by
    have hcomb := ((h0.mul_left (m^2)).sub (h1.mul_left (2 * m))).add h2
    have hfun : (fun k : ℕ => m^2 * poisson m k - 2 * m * ((k:ℝ) * poisson m k) +
        (k:ℝ)^2 * poisson m k) = (fun k : ℕ => (m - (k:ℝ))^2 * poisson m k) := by
      funext k; ring
    rw [hfun] at hcomb
    have hval : m^2 * 1 - 2 * m * m + (m^2 + m) = m := by ring
    rwa [hval] at hcomb
  have hpt : ∀ k : ℕ, |m - (k:ℝ)| * poisson m k ≤
      Real.sqrt m * poisson m k + (1 / Real.sqrt m) * ((m - (k:ℝ))^2 * poisson m k) := by
    intro k
    have hx : |m - (k:ℝ)| ≤ Real.sqrt m + (m - (k:ℝ))^2 / Real.sqrt m := by
      rw [← mul_le_mul_right hs, add_mul, div_mul_cancel₀ _ hs.ne']
      nlinarith [sq_nonneg (|m - (k:ℝ)| - Real.sqrt m), sq_abs (m - (k:ℝ)),
        abs_nonneg (m - (k:ℝ))]
    have hmul := mul_le_mul_of_nonneg_right hx (hp k)
    calc |m - (k:ℝ)| * poisson m k
        ≤ (Real.sqrt m + (m - (k:ℝ))^2 / Real.sqrt m) * poisson m k := hmul
      _ = Real.sqrt m * poisson m k + (1 / Real.sqrt m) * ((m - (k:ℝ))^2 * poisson m k) := by
          ring
  calc ∑ k ∈ range N, |m - (k:ℝ)| * poisson m k
      ≤ ∑ k ∈ range N, (Real.sqrt m * poisson m k +
          (1 / Real.sqrt m) * ((m - (k:ℝ))^2 * poisson m k)) :=
        sum_le_sum (fun k _ => hpt k)
    _ = Real.sqrt m * (∑ k ∈ range N, poisson m k) +
          (1 / Real.sqrt m) * (∑ k ∈ range N, (m - (k:ℝ))^2 * poisson m k) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ Real.sqrt m * 1 + (1 / Real.sqrt m) * m := by
        gcongr
        · exact sum_le_hasSum (range N) (fun k _ => hp k) h0
        · exact sum_le_hasSum (range N) (fun k _ => mul_nonneg (sq_nonneg _) (hp k)) hvar
    _ = 2 * Real.sqrt m := by
        field_simp [hs.ne']
        nlinarith [hsq]

end
end SlotMatch.Cut
#print axioms SlotMatch.Cut.pois_deviation
