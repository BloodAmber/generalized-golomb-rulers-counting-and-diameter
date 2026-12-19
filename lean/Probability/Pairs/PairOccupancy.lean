import Probability.Pairs.PairTail
import Probability.Windows.IntervalProbability

noncomputable section
namespace RulerInterval.Pairs
open Finset Real Filter Classical
variable {f : ℕ → ℕ} {c ε : ℝ}

theorem occupancy (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c)
    (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, ∀ u : ℕ → ℝ, (∀ k, u k ∈ Set.Icc (0:ℝ) 1) →
      ((exceptions n f c ε u).card:ℝ)/(sets n f).card ≤
        4*exp (-a*(layer c n:ℝ)^2) := by
  let b := min (1/2) (ε/2/c)
  have hb : 0 < b := by unfold b; positivity
  have hb1 : b ≤ 1/2 := min_le_left _ _
  have hb2 : b*c ≤ ε/2 := (le_div_iff₀ hc).mp (min_le_right _ _)
  obtain ⟨d,hd,ht⟩ := large_tail hc hl hu (show 0 < ε/4 by positivity)
  let a := min d (b*c/4)
  refine ⟨a,by unfold a; positivity,?_⟩
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (layer_limit hc))
  filter_upwards [ht,gap_limit hc hl hu hb,(layer_limit hc).eventually
    (row_budget hc hu (show 0 < ε/4 by positivity)),hlog.eventually (eventually_ge_atTop 1)]
    with n htail hgap hbud hk u hu'
  let K := layer c n
  let F := strategy K f u
  let M := (sets n f).card * exp (-a*(K:ℝ)^2)
  have hg : ((gapExceptions n f c b).card:ℝ) ≤ M := by
    apply hgap.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    change -(b*c/4)*(K:ℝ)^2*log K ≤ -a*(K:ℝ)^2
    have hh : 1 ≤ log K := hk
    linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ b*c/4*(K:ℝ)^2 by positivity),
      mul_le_mul_of_nonneg_right (show a ≤ b*c/4 from min_le_right _ _) (sq_nonneg (K:ℝ))]
  have ht' (G : List ℕ → ℕ → ℝ) (h : ∀ g x, |G g x| ≤ 1) :
      ((large n f c (ε/4) G).card:ℝ) ≤ M := by
    apply (htail _ h).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (show a ≤ d from min_le_left _ _)) (sq_nonneg _))
  have hf : ∀ g x, |F g x| ≤ 1 := strategy_bound K f hu'
  have h1 := ht' (outside K) (outside_bound K)
  have h2 := ht' F hf
  have h3 := ht' (-F) (by simpa using hf)
  have hs := cover (n:=n) (f:=f) hc he hb1 hb2 hbud hu'
  have hcount := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have hr := Nat.cast_le (α:=ℝ) |>.mpr hcount
  push_cast at hr
  rw [div_le_iff₀ (sets_pos n f)]
  unfold M F K at *
  linarith

end RulerInterval.Pairs
#print axioms RulerInterval.Pairs.occupancy
