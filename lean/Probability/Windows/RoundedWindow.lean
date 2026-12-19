import Probability.Windows.ContinuousWindow

noncomputable section
open Classical Finset RulerWindowTV RulerMixing Rounding Real Filter Topology RulerEntropy
namespace LMScale

lemma round_limit {K r : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (hr : Tendsto (fun i => relativeSize (K i) (r i)) atTop (𝓝 0)) :
    Tendsto (fun i => 6*(r i:ℝ)/((K i:ℝ)+1)) atTop (𝓝 0) := by
  have h : Tendsto (fun i => 6*relativeSize (K i) (r i)) atTop (𝓝 0) := by
    simpa using hr.const_mul (6:ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun i => by positivity) ?_
  filter_upwards [hK.eventually (eventually_ge_atTop 1)] with i hi
  have hx : 1 ≤ base (K i) :=
    one_le_exp (by have := log_nonneg (Nat.one_le_cast.mpr hi : (1:ℝ) ≤ K i); positivity)
  have he := (pow_le_pow_right₀ hx (by decide : 18 ≤ 120)).trans_eq (base_pow (K i) hi)
  unfold relativeSize
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (by linarith)) (by norm_num)

theorem rounded_window {K t m r s : ℕ → ℕ}
    (S : ∀ i, Finset (Fin (m i) → Fin (K i+1)))
    (hK : Tendsto K atTop atTop)
    (hs : Tendsto s atTop atTop)
    (hb : Tendsto (fun i => relativeSize (K i) (s i)) atTop (𝓝 0))
    (hr : Tendsto (fun i => relativeSize (K i) (r i)) atTop (𝓝 0))
    (hrm : ∀ i, r i ≤ m i)
    (h : ∀ᶠ i in atTop, t i ≤ K i ∧ m i = K i*(K i+1)/2+t i ∧
      (∀ x ∈ S i, Attains (K i) (t i) x) ∧
      classes (K i) (t i) ⊆ (S i).image (fun x => unoriented (gaps x))) :
    Tendsto (fun i => continuousError (r i) (s i) (S i)) atTop (𝓝 0) ∧
    Tendsto (fun i => tv (jointRandWindow (hrm i) (uniformWords (S i)))
      (indepRandWindow (m i) (r i) (target (K i) (r i)))) atTop (𝓝 0) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hK)
  have hn : ∀ᶠ i in atTop, (S i).Nonempty := by
    filter_upwards [h,hK.eventually (eventually_ge_atTop 30),
      hlog.eventually (eventually_ge_atTop 12000000)] with i hi hk hl
    have hp := (entropy_gap hi.1 hk hl).1
    exact card_pos.mp ((Nat.cast_pos.mp hp).trans_le
      ((card_le_card hi.2.2.2).trans card_image_le))
  have hu := (growing_window S hK hs hb hr h).add (round_limit hK hr)
  rw [add_zero] at hu
  have hc : Tendsto (fun i => continuousError (r i) (s i) (S i)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [hn] with i hi
      exact (tv_nonneg _ _).trans (joint_le (s i) (hrm i) hi)
    · filter_upwards [hn] with i hi
      exact continuous_bound _ _ hi
  refine ⟨hc,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall fun i => tv_nonneg _ _) ?_⟩
  filter_upwards [hn] with i hi
  exact joint_le _ _ hi

#print axioms rounded_window
end LMScale
