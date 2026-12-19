import Probability.Windows.IntervalMarginal
noncomputable section
namespace RulerInterval
open Real Filter Topology Finset Classical
variable {c ε : ℝ} {f : ℕ → ℕ} {r : ℕ} {α : Type} [Fintype α]

def eventTest (label : (Fin r → ℕ) → α) (S : Finset α) (w : Fin r → ℕ) : ℝ :=
  if label w ∈ S then 1 else 0

def tvExceptions (n : ℕ) (f : ℕ → ℕ) (c ε : ℝ) (label : (Fin r → ℕ) → α) :=
  (sets n f).filter fun A => gaps A < r ∨ ∃ S : Finset α,
    ε < |windowTest (eventTest label S) A - roundedMean (layer c n) (eventTest label S)|

lemma union_estimate (n : ℕ) (f : ℕ → ℕ) (c ε : ℝ) (label : (Fin r → ℕ) → α)
    {b : ℝ} (hb : ∀ S : Finset α,
      ((discreteExceptions n f c ε (eventTest label S)).card:ℝ)/(sets n f).card ≤ b) :
    ((tvExceptions n f c ε label).card:ℝ)/(sets n f).card ≤ 2^(Fintype.card α)*b := by
  let E := fun S => discreteExceptions n f c ε (eventTest label S)
  have hs : tvExceptions n f c ε label ⊆ univ.biUnion E := by
    intro A ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    rcases h with h|⟨S,h⟩
    · exact mem_biUnion.mpr ⟨∅,mem_univ _,mem_filter.mpr ⟨ha,Or.inl h⟩⟩
    · refine mem_biUnion.mpr ⟨S,mem_univ _,mem_filter.mpr ⟨ha,?_⟩⟩
      by_cases hl : gaps A < r
      · exact Or.inl hl
      · rw [windowTest,if_neg hl] at h
        exact Or.inr h
  have hcard := (card_le_card hs).trans card_biUnion_le
  calc
    _ ≤ (∑ S, ((E S).card:ℝ))/(sets n f).card := by
      gcongr
      exact_mod_cast hcard
    _ ≤ ∑ _S : Finset α, b := by rw [sum_div]; exact sum_le_sum fun S _ => hb S
    _ = _ := by simp [Fintype.card_finset]

theorem flexible_tv (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c)
    (he : 0 < ε) :
    ∃ z₀ : ℝ, ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, z₀ ≤ z → z ≤ width (layer c n) → ∀ r : ℕ, 1 ≤ r → (r:ℝ) ≤ min ε 1/400*z →
      ∀ (α : Type) [Fintype α] (label : (Fin r → ℕ) → α),
      (Fintype.card α:ℝ) ≤ c*(layer c n:ℝ)^2/z^2 →
      ((tvExceptions n f c ε label).card:ℝ)/(sets n f).card ≤
        3*exp (-(c*(layer c n:ℝ)^2/z^2)) := by
  obtain ⟨z₀,h⟩ := flexible_interval hc hl hu he
  refine ⟨z₀,?_⟩
  filter_upwards [h] with n ht z hz hzw r hr hr' β inst label hsize
  have h := union_estimate n f c ε label (fun S =>
    ht z hz hzw r hr hr' (eventTest label S) (by intro w; unfold eventTest; split <;> norm_num))
  refine h.trans ?_
  have h2 : (2:ℝ)^(Fintype.card β) ≤ exp (Fintype.card β) := by
    rw [← mul_one (Fintype.card β:ℝ),Real.exp_nat_mul]
    gcongr
    linarith [Real.add_one_le_exp 1]
  apply le_trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  rw [mul_left_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  rw [show 9*c*(layer c n:ℝ)^2/(4*z^2) =
    9/4*(c*(layer c n:ℝ)^2/z^2) by ring]
  linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card β)]

theorem simultaneous_tv (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c)
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r : ℕ, 1 ≤ r → (r:ℝ) ≤ min ε 1/400*width (layer c n) →
      ∀ (α : Type) [Fintype α] (label : (Fin r → ℕ) → α),
      (Fintype.card α:ℝ) ≤ c*(layer c n:ℝ)^2/width (layer c n)^2 →
      ((tvExceptions n f c ε label).card:ℝ)/(sets n f).card ≤
        3*exp (-(c*(layer c n:ℝ)^2/width (layer c n)^2)) := by
  obtain ⟨z₀,h⟩ := flexible_tv hc hl hu he
  filter_upwards [h,(width_top.comp (layer_limit hc)).eventually (eventually_ge_atTop z₀)]
    with n ht hz
  exact ht _ hz le_rfl

end RulerInterval
#print axioms RulerInterval.simultaneous_tv
#print axioms RulerInterval.union_estimate
#print axioms RulerInterval.flexible_tv
