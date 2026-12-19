import Diameter.Grid.CellPotential

noncomputable section
namespace RulerGrid
open Finset Real
variable {N h : ℕ} {A : Finset ℕ} {p b c t a : ℝ} {f : ℕ → ℕ}

lemma lift_sub (ha : A ⊆ range N) (σ : Draw N h) :
    A.image (lifted σ) ⊆ range (N*h) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have ht := Nat.mul_le_mul_left h (show y+1 ≤ N from mem_range.mp (ha hy))
  rw [Nat.mul_add,Nat.mul_one,mul_comm h N] at ht
  exact mem_range.mpr (by unfold lifted; have := (σ (index N y)).isLt; omega)

lemma lift_spaced (hs : spaced A 2) (σ : Draw N h) :
    spaced (A.image (lifted σ)) h := by
  intro x hx y hy hxy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have ht := Nat.mul_le_mul_left h (hs i hi j hj ((lift_strict σ).lt_iff_lt.mp hxy))
  rw [Nat.mul_add] at ht
  unfold lifted
  have := (σ (index N i)).isLt
  omega

lemma beyond (ha : A ⊆ range N) {d : ℕ} (hd : N ≤ d) : pairs A d = 0 := by
  apply Nat.cast_injective (R:=ℝ)
  rw [← energy_count,Nat.cast_zero,energy]
  apply sum_eq_zero
  intro x _
  apply sum_eq_zero
  intro y hy
  have := mem_range.mp (ha hy)
  simp [show y-x ≠ d by omega]

theorem realize (ha : A ⊆ range N) (hs : spaced A 2) (hh : 0 < h)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : 0 ≤ b) (ht : 0 < t)
    (hcost : (exp t-1)*b < t*c)
    (hsmall : (N:ℝ)*h*4*exp (-a) < 1)
    (hslack : 4*a ≤ (t*c-(exp t-1)*b)*(h:ℝ)^p)
    (hf : ∀ d ≥ h, c*(d:ℝ)^p ≤ f d)
    (hA : ∀ k : ℕ, 0 < k → (pairs A k:ℝ) ≤ b*h*(h:ℝ)^p*(k:ℝ)^p) :
    ∃ B ⊆ range (N*h), B.card = A.card ∧ ∀ d, pairs B d ≤ f d := by
  obtain ⟨σ,hσ⟩ := simultaneous ha hh (range (N*h)) t a (by simpa using hsmall)
  refine ⟨_,lift_sub ha σ,card_image_of_injective _ (lift_strict σ).injective,fun d => ?_⟩
  by_cases hd : d < h
  · rw [separated_vanish (lift_spaced hs σ) hd]
    exact Nat.zero_le _
  by_cases hn : N*h ≤ d
  · rw [beyond (lift_sub ha σ) hn]
    exact Nat.zero_le _
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine le_trans ?_ (hf d (by omega))
  apply le_of_mul_le_mul_left _ ht
  have h1 := hσ d (mem_range.mpr (by omega))
  have h2 := mul_le_mul_of_nonneg_left (jitter_mean_le hh hp hp' hb hA (by omega : 0 < d))
    (sub_nonneg.mpr (one_le_exp_iff.mpr ht.le))
  have h3 := hslack.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) (Nat.cast_le.mpr (le_of_not_gt hd)) hp)
    (sub_nonneg.mpr hcost.le))
  linarith

lemma choose_tilt (hb : 0 < b) (hbc : b < c) :
    ∃ t : ℝ, 0 < t ∧ (exp t-1)*b < t*c := by
  let u := (c/b-1)/2
  have hu : 0 < u := by unfold u; linarith [(one_lt_div hb).mpr hbc]
  have hp : 0 < 1+u := by positivity
  refine ⟨log (1+u),log_pos (by linarith),?_⟩
  rw [exp_log hp]
  have h1 := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 hp.le
  rw [sub_mul,inv_mul_cancel₀ hp.ne'] at h2
  have h3 : (1+u)*b < c := by
    unfold u
    linarith [div_mul_cancel₀ c hb.ne']
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith [mul_lt_mul_of_pos_left h3 hu,mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ c)]

end RulerGrid
#print axioms RulerGrid.realize
#print axioms RulerGrid.choose_tilt
