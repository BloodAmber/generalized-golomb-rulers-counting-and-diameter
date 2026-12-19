import Counting.LowerBounds.AdaptiveGain
import Counting.Interval.GapLimit

noncomputable section
namespace RulerInterval
open Real Filter Finset
variable {c : ℝ} {f : ℕ → ℕ} {r : ℕ}

def rawExceptions (n : ℕ) (f : ℕ → ℕ) (c : ℝ) (s : ℕ) (t : ℝ)
    (u : (Fin r → ℕ) → ℝ) :=
  (sets n f).filter fun A =>
    gaps A < r ∨ tolerance (layer c n) r s c t <
      |empiricalRaw u (code A).2 - roundedMean (layer c n) u|

lemma empiricalRaw_neg (u : (Fin r → ℕ) → ℝ) (g : List ℕ) :
    empiricalRaw (-u) g = -empiricalRaw u g := by
  have h (l : List ℕ) : cumulative (block r (-u)) l = -cumulative (block r u) l := by
    induction l with
    | nil => simp [cumulative]
    | cons x l ih =>
      rw [cumulative,cumulative,ih]
      unfold block
      split <;> simp
      ring
  rw [empiricalRaw,empiricalRaw,h,neg_div]

theorem adaptive_tail (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 < t → t ≤ 1/4 →
      40 ≤ (t^2/4)*log (layer c n) → ∀ r s : ℕ, 1 ≤ r →
      (r:ℝ) ≤ c/8*(layer c n:ℝ)^2 → ∀ u : (Fin r → ℕ) → ℝ, (∀ w, |u w| ≤ 1) →
      ((rawExceptions n f c s t u).card:ℝ) ≤
        3*(sets n f).card*exp (-(c*(t^2/4))*(layer c n:ℝ)^2) := by
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (layer_limit hc))
  filter_upwards [uniform_rate hc hl hu,gap_limit hc hl hu (by norm_num : (0:ℝ)<1/2),
    hlog.eventually (eventually_ge_atTop 1),(layer_limit hc).eventually (eventually_gt_atTop 0)]
    with n rate hgap hlog' hk t ht ht' hready r s hr hr' u hb
  let K := layer c n
  have hk' : 0 < (K:ℝ) := Nat.cast_pos.mpr hk
  have hlg : 1 ≤ log K := hlog'
  let B := fun v : (Fin r → ℕ) → ℝ => (sets n f).filter fun A =>
    c/4*(K:ℝ)^2 ≤ gaps A ∧ roundedMean K v + tolerance K r s c t < empiricalRaw v (code A).2
  let F := (sets n f).card*exp (-(c*(t^2/4))*(K:ℝ)^2)
  have bound (v : (Fin r → ℕ) → ℝ) (hv : ∀ w, |v w| ≤ 1) : ((B v).card:ℝ) ≤ F := by
    have hm (A) (ha : A ∈ B v) := (mem_filter.mp ha).2.1
    have hn (A) (ha : A ∈ B v) : A.Nonempty := by
      have h : (0:ℝ) < gaps A := lt_of_lt_of_le (by positivity) (hm A ha)
      have := Nat.cast_pos.mp h
      unfold gaps at this
      exact card_pos.mp (by omega)
    apply rate _ (by positivity) (by nlinarith) hready _ (filter_subset _ _) hn _
      (strategy_bound K (show 0 < s+r by omega) (block_bound hv)) t ht.le ht'
    intro A ha
    have h := adaptive_gain (s:=s) hc hk' ht hr hr' hv
      (g:=(code A).2) (by rw [word_len]; exact hm A ha) (mem_filter.mp ha).2.2
    rw [word_len] at h
    exact profit hc ht (hm A ha) le_rfl h
  have hg : ((gapExceptions n f c (1/2)).card:ℝ) ≤ F := by
    refine hgap.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
    change -(1/2*c/4)*(K:ℝ)^2*log K ≤ -(c*(t^2/4))*(K:ℝ)^2
    have h : t^2 ≤ 1/2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ c*(K:ℝ)^2 by positivity),
      mul_le_mul_of_nonneg_left hlg (show 0 ≤ c*(K:ℝ)^2 by positivity)]
  have hsub : rawExceptions n f c s t u ⊆ gapExceptions n f c (1/2) ∪ B u ∪ B (-u) := by
    intro A ha
    obtain ⟨ha,hbad⟩ := mem_filter.mp ha
    by_cases h : c/4*(K:ℝ)^2 ≤ gaps A
    · have hrA : r ≤ gaps A := Nat.cast_le (α:=ℝ) |>.mp (hr'.trans
        ((show c/8*(K:ℝ)^2 ≤ c/4*(K:ℝ)^2 by nlinarith [show 0 ≤ c*(K:ℝ)^2 by positivity]).trans h))
      rcases lt_abs.mp (hbad.resolve_left (not_lt.mpr hrA)) with h1|h1
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ha,h,by unfold K; linarith⟩))
      · have he : roundedMean K (-u) = -roundedMean K u := by
          simp [roundedMean,sum_neg_distrib]
        refine mem_union_right _ (mem_filter.mpr ⟨ha,h,?_⟩)
        rw [he,empiricalRaw_neg]
        unfold K
        linarith
    · refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ha,?_⟩))
      apply lt_abs.mpr
      right
      unfold K at h
      linarith
  have hcount := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have hreal := Nat.cast_le (α:=ℝ) |>.mpr hcount
  push_cast at hreal
  have hn := bound (-u) (by simpa using hb)
  change _ ≤ 3*(sets n f).card*exp (-(c*(t^2/4))*(K:ℝ)^2)
  have hu' := bound u hb
  unfold F at hg hn hu'
  linarith

end RulerInterval
#print axioms RulerInterval.adaptive_tail
