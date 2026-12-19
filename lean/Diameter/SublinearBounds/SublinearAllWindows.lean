import Diameter.Sublinear.SublinearTail
noncomputable section
namespace Sublinear.Settings
open Finset RulerWindowTV RulerMixing Real
variable (s : Settings) {r m : ℕ}

lemma gap_error (gap : ℕ) (hg : 40 * log s.K ≤ (gap:ℝ)) :
    (21/25:ℝ)^((gap+1)/2) ≤ 1/(s.K:ℝ)^3 := by
  have hk : 0 < (s.K:ℝ) := Nat.cast_pos.mpr s.size
  have h : (gap:ℝ) ≤ 2 * (((gap+1)/2:ℕ):ℝ) := by
    exact_mod_cast (show gap ≤ 2*((gap+1)/2) by omega)
  calc
    _ ≤ exp (-4/25)^((gap+1)/2) := pow_le_pow_left₀ (by norm_num)
      (by linarith [add_one_le_exp (-4/25)]) _
    _ = exp ((((gap+1)/2:ℕ):ℝ) * (-4/25)) := (exp_nat_mul _ _).symm
    _ ≤ exp (-(3 * log s.K)) := exp_le_exp.mpr (by linarith [Nat.cast_nonneg gap (α:=ℝ)])
    _ = _ := by
      rw [exp_neg,one_div]
      congr 1
      simpa [exp_log hk] using exp_nat_mul (log s.K) 3

lemma early_windows (E : (Fin r → s.Letter) → Bool) (w : Fin m → s.Letter)
    (n gap : ℕ) :
    s.score E (range n) w ≤ (gap:ℝ)+1 + s.score E ((range n).filter (gap < ·)) w := by
  unfold score
  rw [← sum_filter_add_sum_filter_not (range n) (fun j => gap < j)]
  have hsub : ((range n).filter (fun j => ¬ gap < j)) ⊆ range (gap+1) := by
    intro j hj
    simp only [mem_filter,mem_range] at hj ⊢
    omega
  rw [add_comm]
  apply add_le_add_right
  calc
    _ ≤ ∑ _j ∈ (range n).filter (fun j => ¬ gap < j), (1:ℝ) := by
      apply sum_le_sum
      intro j _
      split <;> norm_num
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      simpa using (Nat.cast_le.mpr (card_le_card hsub) : (_:ℝ) ≤ _)

theorem all_windows (E : (Fin r → s.Letter) → Bool) (n gap : ℕ)
    (hn : n+r ≤ m+1) (hb : 0 < r+gap) (hg : 40*log s.K ≤ (gap:ℝ))
    {η : ℝ} (he : 0 < η) (t : ℝ) :
    let b := r+gap
    let q := s.eventMass E + 2/(s.K:ℝ)^3
    ∑ w ∈ univ.filter (fun w : Fin m → s.Letter =>
        (gap:ℝ)+1 + n*(1+η)*q + t ≤ s.score E (range n) w),
        markovPathDist s.chain m w ≤ b*exp (-(log (1+η)*t/b)) := by
  intro b q
  let S := (range n).filter (gap < ·)
  let θ := log (1+η)
  have ht : 0 < θ := log_pos (by linarith)
  have he' : exp θ = 1+η := exp_log (by positivity)
  have hθ : η ≤ θ*(1+η) := by
    have h := add_one_le_exp (-θ)
    rw [exp_neg,he',← one_div,le_div_iff₀ (by positivity : 0 < 1+η)] at h
    linarith
  have hp : 0 ≤ s.eventMass E :=
    pushforward_nonneg E (isProb_markovPathFromDist s.chain s.π_prob r).nonneg _
  have hq : s.eventBound E gap ≤ q := by
    unfold eventBound q
    rw [show 2/(s.K:ℝ)^3 = 2*(1/(s.K:ℝ)^3) by ring]
    linarith [s.gap_error gap hg]
  have hq0 : 0 ≤ s.eventBound E gap := by unfold eventBound; positivity
  have hcard : (S.card:ℝ) ≤ n := by
    exact_mod_cast ((card_le_card (filter_subset _ (range n))).trans (card_range n).le :
      S.card ≤ n)
  have hc : S.card*((exp θ-1)*s.eventBound E gap) ≤ θ*(n*(1+η)*q) := by
    rw [he',add_sub_cancel_left]
    calc
      _ ≤ (n:ℝ)*((θ*(1+η))*q) := mul_le_mul hcard
        (mul_le_mul hθ hq hq0 (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have hs (j) (hj : j ∈ S) : gap < j ∧ j+r ≤ m := by
    simp only [S,mem_filter,mem_range] at hj
    omega
  refine le_trans ?_ (s.window_tail E S gap hb hs ht.le (θ*t/b))
  apply sum_le_sum_of_subset_of_nonneg _ (fun w _ _ => (isProb_markovPathDist s.chain m).nonneg w)
  intro w hw
  have hw' := (mem_filter.mp hw).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have hearly : s.score E (range n) w ≤ (gap:ℝ)+1+s.score E S w :=
    s.early_windows E w n gap
  have hx : n*(1+η)*q+t ≤ s.score E S w := by linarith
  have hb' : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  change _ + (b:ℝ)*(θ*t/b) ≤ _
  rw [mul_div_cancel₀ _ hb'.ne']
  linarith [mul_le_mul_of_nonneg_left hx ht.le]

end Sublinear.Settings
#print axioms Sublinear.Settings.all_windows
