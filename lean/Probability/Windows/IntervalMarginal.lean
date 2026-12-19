import Probability.Windows.GrowingInterval

noncomputable section
namespace RulerInterval
open Real Filter Topology Finset Classical
variable {c ε : ℝ} {f : ℕ → ℕ} {r : ℕ}

/-- Use the zero vector when no complete window is available. -/
def windowTest (u : (Fin r → ℕ) → ℝ) (A : Finset ℕ) :=
  if gaps A < r then u 0 else empiricalRaw u (code A).2

def sampleMean (n : ℕ) (f : ℕ → ℕ) (u : (Fin r → ℕ) → ℝ) :=
  (∑ A ∈ sets n f, windowTest u A) / (sets n f).card

lemma windowTest_bound (hr : 1 ≤ r) {u : (Fin r → ℕ) → ℝ}
    (hb : ∀ w, |u w| ≤ 1) (A : Finset ℕ) : |windowTest u A| ≤ 1 := by
  unfold windowTest
  split
  · exact hb _
  next h =>
    have hg : r ≤ (code A).2.length := by rw [word_len]; omega
    rw [empiricalRaw_eq hr hg,abs_div,abs_of_nonneg (by positivity : 0 ≤
      (((code A).2.length-r+1:ℕ):ℝ)),div_le_iff₀ (by positivity)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact (sum_le_sum (fun i _ => hb _)).trans (by simp)

lemma sample_bound (n : ℕ) (f : ℕ → ℕ) (c : ℝ) (he : 0 < ε) (hr : 1 ≤ r)
    {u : (Fin r → ℕ) → ℝ} (hb : ∀ w, |u w| ≤ 1) :
    |sampleMean n f u - roundedMean (layer c n) u| ≤
      ε + 2 * (((discreteExceptions n f c ε u).card:ℝ)/(sets n f).card) := by
  let b := roundedMean (layer c n) u
  let E := discreteExceptions n f c ε u
  have hs : E ⊆ sets n f := filter_subset _ _
  have h (A) (ha : A ∈ sets n f) :
      |windowTest u A - b| ≤ ε + (if A ∈ E then (2:ℝ) else 0) := by
    split
    · exact (abs_sub _ _).trans (by linarith [windowTest_bound hr hb A,
        show |b| ≤ 1 from rounded_bound _ hr hb])
    next h =>
      have h' := mt (fun hx => mem_filter.mpr ⟨ha,hx⟩ : _ → A ∈ E) h
      rw [windowTest,if_neg (not_or.mp h').1,add_zero]
      exact le_of_not_gt (not_or.mp h').2
  have ht := (abs_sum_le_sum_abs (fun A => windowTest u A - b) (sets n f)).trans
    (sum_le_sum h)
  rw [sum_sub_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr hs] at ht
  simp only [sum_const,nsmul_eq_mul] at ht
  have hp := sets_pos n f
  unfold sampleMean
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,add_mul,
    mul_assoc (2:ℝ),div_mul_cancel₀ _ hp.ne']
  exact ht.trans_eq (by unfold E; ring)

/-- Uniform test convergence for a uniform ruler followed by a uniform valid start. -/
theorem uniform_sample (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c)
    (r : ℕ → ℕ) (hr : ∀ᶠ n in atTop, 1 ≤ r n)
    (hg : Tendsto (fun n => (r n:ℝ)/width (layer c n)) atTop (𝓝 0))
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : (Fin (r n) → ℕ) → ℝ, (∀ w, |u w| ≤ 1) →
      |sampleMean n f u - roundedMean (layer c n) u| < ε := by
  let bad (n : ℕ) (u : (Fin (r n) → ℕ) → ℝ) :=
    (∀ w, |u w| ≤ 1) ∧ ε ≤ |sampleMean n f u - roundedMean (layer c n) u|
  let v (n : ℕ) := if h : ∃ u, bad n u then h.choose else 0
  have hb (n) : ∀ w, |v n w| ≤ 1 := by
    unfold v
    split
    next h => exact h.choose_spec.1
    · simp
  have ht := growing_probability hc hl hu (half_pos he) r hr hg v hb
  filter_upwards [hr,ht.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))]
    with n hn hs u hu'
  by_contra! h
  have ex : ∃ w, bad n w := ⟨u,hu',h⟩
  have hv : bad n (v n) := by rw [show v n = ex.choose by simp [v,ex]]; exact ex.choose_spec
  linarith [hv.2,sample_bound n f c (half_pos he) hn (hb n)]

theorem marginal_tv (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c)
    (r : ℕ → ℕ) (hr : ∀ᶠ n in atTop, 1 ≤ r n)
    (hg : Tendsto (fun n => (r n:ℝ)/width (layer c n)) atTop (𝓝 0))
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ S : Set (Fin (r n) → ℕ),
      |sampleMean n f (S.indicator (fun _ => 1)) -
        roundedMean (layer c n) (S.indicator (fun _ => 1))| < ε := by
  filter_upwards [uniform_sample hc hl hu r hr hg he] with n hn S
  apply hn
  intro w
  simp only [Set.indicator]
  split <;> norm_num

end RulerInterval
#print axioms RulerInterval.uniform_sample
#print axioms RulerInterval.marginal_tv
