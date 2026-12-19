import Diameter.SmallExponent.CellFirstOrder
noncomputable section
namespace RulerGrid
open Real Filter Topology Sublinear

/-- First choose a small positive exponent. After fixing that exponent and the
capacity sequence, take sufficiently many marks. The threshold in the number
of marks may depend on the entire capacity sequence. -/
theorem small_exponent_rulers {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (c : ℝ) (f : ℕ → ℕ), 0 < c →
      Tendsto (fun d : ℕ => (f d:ℝ)/(d:ℝ)^p) atTop (𝓝 c) →
      ∀ᶠ n : ℕ in atTop, ∃ A : Finset ℕ, A.card = n ∧
        Superlinear.optimal f (n-1) A ∧
        |(1-(Marks.diameter A:ℝ)/((n:ℝ)*((n:ℝ)/c)^(1/(p+1)))) /
          (p*log (1/p))-1| < ε := by
  have hl := first_order.eventually (Metric.ball_mem_nhds (1:ℝ) hε)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,hl] with p hp hp' he
  intro c f hc hf
  have hd := diameter_formula hp hp'.le hc hf
  have hs := ((hd.const_sub 1).div_const (p*log (1/p))).eventually
    (Metric.isOpen_ball.mem_nhds he)
  filter_upwards [hs,attained hp hp'.le hc hf,eventually_ge_atTop 1] with n h hn hn'
  obtain ⟨A,hA,hD⟩ := hn
  refine ⟨A,hA.1.trans (Nat.sub_add_cancel hn'),⟨hA,?_⟩,?_⟩
  · intro B hB
    rw [hD]
    exact Nat.sInf_le (s:=spans f n) ⟨B,hB,rfl⟩
  rw [hD,← Real.dist_eq]
  exact h

end RulerGrid
#print axioms RulerGrid.small_exponent_rulers
