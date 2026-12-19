import Probability.Pairs.PairSeries

noncomputable section
namespace RulerInterval.Pairs
open Real Filter Finset Topology
variable {c ε : ℝ} {f : ℕ → ℕ}

def law (c : ℝ) (x : Sample) := histogram (layer c x.1) (revWord x.2)

lemma poisson_nonneg (hc : 0 < c) (j : ℕ) : 0 ≤ poisson c j := by
  unfold poisson
  positivity

theorem coefficient (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c) (k : ℕ) :
    Tendsto (fun x => law c x k) (typical c f) (𝓝 (poisson c k)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    apply Metric.tendsto_nhds.mpr
    intro ε he
    let s := min (ε/4) 1
    have hs : 0 < s := by unfold s; positivity
    have hs' : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.le,min_le_right _ _⟩
    have hε : s ≤ ε/4 := min_le_left _ _
    have hlim : Tendsto (fun x => ∑ j ∈ range k, law c x j*s^j) (typical c f)
        (𝓝 (∑ j ∈ range k, poisson c j*s^j)) :=
      tendsto_finset_sum _ fun j hj => (ih j (mem_range.mp hj)).mul_const _
    have ht := (pgf_limit hc hl hu hs').sub hlim
    filter_upwards [Metric.tendsto_nhds.mp ht (ε/4*s^k) (by positivity)] with x hx
    have hp := partial_gap (hist_nonneg (layer c x.1) (revWord x.2))
      (hist_sum _ _) hs' (hist_pgf _ _ s) k
    change |seriesAt c s x - ∑ j ∈ range (k+1), law c x j*s^j| ≤ _ at hp
    have hq := partial_gap (poisson_nonneg hc) (poisson_sum c) hs' (poisson_pgf c s) k
    rw [sum_range_succ,pow_succ] at hp hq
    rw [Real.dist_eq] at hx ⊢
    apply lt_of_mul_lt_mul_right _ (pow_nonneg hs.le k)
    rw [← abs_of_pos (pow_pos hs k),← abs_mul,abs_lt,abs_of_pos (pow_pos hs k)]
    have hs1 := mul_le_mul_of_nonneg_right hε (pow_nonneg hs.le k)
    have hs2 := mul_pos he (pow_pos hs k)
    constructor <;> linarith [(abs_le.mp hp).1,(abs_le.mp hp).2,
      (abs_le.mp hq).1,(abs_le.mp hq).2,(abs_lt.mp hx).1,(abs_lt.mp hx).2]

theorem poisson_tv (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c)
    (he : 0 < ε) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ᶠ n in atTop,
      (((sets n f).filter fun A =>
        ε ≤ distMass (histogram (layer c n) (revWord A)) (poisson c)).card:ℝ) /
          (sets n f).card ≤ C*exp (-a*(layer c n:ℝ)^2) := by
  obtain ⟨k,hk⟩ := ((poisson_sum c).tendsto_sum_nat.eventually
    (lt_mem_nhds (show 1-ε < 1 by linarith))).exists
  have ht : Tendsto (fun x => ∑ j ∈ range k, min (law c x j) (poisson c j))
      (typical c f) (𝓝 (∑ j ∈ range k, poisson c j)) := by
    apply tendsto_finset_sum
    intro j _
    simpa using (coefficient hc hl hu j).min (tendsto_const_nhds (x:=poisson c j))
  have hall : ∀ᶠ x in typical c f, distMass (law c x) (poisson c) < ε := by
    filter_upwards [ht.eventually (lt_mem_nhds hk)] with x hx
    have hh := mass_upper (hist_nonneg (layer c x.1) (revWord x.2)) (hist_sum _ _)
      (poisson_nonneg hc) (poisson_sum c) k
    unfold law at *
    linarith
  obtain ⟨a,C,ha,hC,h⟩ := hall
  refine ⟨a,C,ha,hC,?_⟩
  filter_upwards [h] with n hn
  simpa [bad,law,not_lt] using hn

end RulerInterval.Pairs
#print axioms RulerInterval.Pairs.coefficient
#print axioms RulerInterval.Pairs.poisson_tv
