import Probability.Windows.IntervalForecast

namespace RulerInterval
open MeasureTheory Filter Topology Marks Real
noncomputable section
variable {r : ℕ} {μ : Measure (Fin r → ℝ)} [IsProbabilityMeasure μ]
variable {f : (Fin r → ℝ) → ℝ} {ε : ℝ}

lemma horizon_limit (h : ChainLaw μ) (hf : Continuous f) (hb : ∀ y, |f y| ≤ 1)
    (he : 0 < ε) :
    ∃ p : ℕ, 0 < p ∧ ∀ᶠ K : ℕ in atTop, ∀ l,
      horizon K (block r (scaled K f)) p l ≤ (∫ y, f y ∂μ)+ε := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  obtain ⟨s,hs,hs'⟩ := ((eventually_ge_atTop 1).and
    (ht.eventually (gt_mem_nhds (show 0 < ε/8 by positivity)))).exists
  refine ⟨2*s+r,by omega,?_⟩
  have hr : Tendsto (fun K : ℕ => 6*r/((K:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun k : ℕ => (le_add_of_nonneg_right zero_le_one : (k:ℝ) ≤ k+1)) tendsto_natCast_atTop_atTop)
  filter_upwards [hr.eventually (gt_mem_nhds (show 0 < ε/8 by positivity)),
    (mean_limit h hf hb).eventually
      (gt_mem_nhds (show (∫ y, f y ∂μ) < (∫ y, f y ∂μ)+ε/2 by linarith))]
    with K hk hm
  intro l
  have ha := horizon_bound K (2*s) (f:=scaled K f) (fun _ => hb _) l
  rw [show (2*s+1)/2=s by omega] at ha
  linarith

/-- Read the reversed word from right to left. Every suffix of length at
least r contributes the test evaluated in the original chronological order. -/
def average (K : ℕ) (f : (Fin r → ℝ) → ℝ) (g : List ℕ) :=
  cumulative (block r (scaled K f)) g.reverse / ((g.length-r+1:ℕ):ℝ)

lemma gain {K p : ℕ} (hp : 0 < p) (hb : ∀ y, |f y| ≤ 1)
    {b : ℝ} (_he : 0 < ε)
    (hu : ∀ l, horizon K (block r (scaled K f)) p l ≤ b+ε/4)
    {g : List ℕ} (hr : 1 ≤ r) (hm : r ≤ g.length)
    (hsize : (r:ℝ)*|b+ε|+2*p ≤ ε/4*g.length)
    (hbad : b+ε < average K f g) :
    ε/(2*p)*g.length ≤ innovation K (strategy K p (block r (scaled K f))) g.reverse := by
  have ht := strategy_gain K hp (block_bound (f:=scaled K f) (fun _ => hb _)) hu g.reverse
  rw [List.length_reverse] at ht
  rw [average,lt_div_iff₀ (by positivity)] at hbad
  rw [Nat.cast_add,Nat.cast_sub hm,Nat.cast_one] at hbad
  have hh : (b+ε)*((r:ℝ)-1) ≤ |b+ε| * r :=
    mul_le_mul (le_abs_self _) (by linarith)
      (sub_nonneg.mpr (by exact_mod_cast hr)) (abs_nonneg _)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

end
end RulerInterval
#print axioms RulerInterval.horizon_limit
#print axioms RulerInterval.gain
