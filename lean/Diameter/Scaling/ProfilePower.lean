import Diameter.Scaling.Scaling

/-!
# Discrete Power-Law Lower Bound for the Normalized Scaling Profile

Independent formalization of the Part III discrete profile estimate:
given `T ≥ 2`, `b : ℕ → ℝ`, `d ≥ 1`, and `shift : ℕ` (in particular `shift = 0` or `shift = 1`),
if the ratio bound
`b j / excess T b j ≤ (1 + 1 / (2 * d)) / (T - j - shift)`
holds for all `1 ≤ j` with `j + shift + 1 < T`, then for every `shift < i ≤ T - 1`:
1. `0 < normProfile T b i`, and
2. `((i - shift) / (T - 1 - shift)) ^ (d + 1) ≤ (normProfile T b i) ^ d`.

The proof uses the downward recurrence `normProfile_rec` together with Bernoulli's inequality
`(1 - 1 / (2 * d * (k - 1))) ^ d ≥ 1 - 1 / k` for `k = T - j - shift ≥ 2`.
-/

namespace RulerScaling

/-- Bernoulli step inequality: for `d ≥ 1` and `k ≥ 2`,
`1 - 1 / k ≤ (1 - 1 / (2 * d * (k - 1))) ^ d`. -/
lemma bernoulli_step_lower {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) :
    1 - 1 / (k : ℝ) ≤ (1 - 1 / (2 * (d : ℝ) * ((k - 1 : ℕ) : ℝ))) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkm1_ge : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
    have : 1 ≤ k - 1 := by omega
    exact_mod_cast this
  have hden_ge : (2 : ℝ) ≤ 2 * (d : ℝ) * ((k - 1 : ℕ) : ℝ) := by nlinarith
  have hden_pos : (0 : ℝ) < 2 * (d : ℝ) * ((k - 1 : ℕ) : ℝ) := by linarith
  have hfrac_le : 1 / (2 * (d : ℝ) * ((k - 1 : ℕ) : ℝ)) ≤ 1 := by
    rw [div_le_one hden_pos]
    linarith
  have hbern :
      1 + (d : ℝ) * (-(1 / (2 * (d : ℝ) * ((k - 1 : ℕ) : ℝ)))) ≤
        (1 + (-(1 / (2 * (d : ℝ) * ((k - 1 : ℕ) : ℝ))))) ^ d :=
    one_add_mul_le_pow (by linarith) d
  have hsimp_rhs :
      1 + (-(1 / (2 * (d : ℝ) * ((k - 1 : ℕ) : ℝ)))) =
        1 - 1 / (2 * (d : ℝ) * ((k - 1 : ℕ) : ℝ)) := by ring
  have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hkm1_sub_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  have hsimp_lhs :
      1 + (d : ℝ) * (-(1 / (2 * (d : ℝ) * ((k - 1 : ℕ) : ℝ)))) =
        1 - 1 / (2 * ((k - 1 : ℕ) : ℝ)) := by
    rw [hkm1_cast]
    field_simp [hd_pos.ne', hkm1_sub_ne]
    ring
  rw [hsimp_lhs, hsimp_rhs] at hbern
  have hk_le : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
    have hnat : k ≤ 2 * (k - 1) := by omega
    exact_mod_cast hnat
  have hinv_le : 1 / (2 * ((k - 1 : ℕ) : ℝ)) ≤ 1 / (k : ℝ) :=
    one_div_le_one_div_of_le hk_pos hk_le
  linarith

/-- Factorization of the one-step lower bound for `k ≥ 2` and `d ≥ 1`. -/
lemma step_factor_eq {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) :
    1 - (1 + 1 / (2 * (d : ℝ))) / (k : ℝ) =
      (((k - 1 : ℕ) : ℝ) / (k : ℝ)) * (1 - 1 / (2 * (d : ℝ) * ((k - 1 : ℕ) : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hkm1_sub_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  rw [hkm1_cast]
  field_simp [hd_pos.ne', hk_pos.ne', hkm1_sub_ne]
  ring

/-- Positivity of the one-step factor `1 - r` under the ratio upper bound. -/
lemma step_factor_pos {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) {r : ℝ}
    (hr : r ≤ (1 + 1 / (2 * (d : ℝ))) / (k : ℝ)) :
    0 < 1 - r := by
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkm1_ge : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
    have : 1 ≤ k - 1 := by omega
    exact_mod_cast this
  have hden_ge : (2 : ℝ) ≤ 2 * (d : ℝ) * ((k - 1 : ℕ) : ℝ) := by nlinarith
  have hden_pos : (0 : ℝ) < 2 * (d : ℝ) * ((k - 1 : ℕ) : ℝ) := by linarith
  have hfrac_lt : 1 / (2 * (d : ℝ) * ((k - 1 : ℕ) : ℝ)) < 1 := by
    rw [div_lt_one hden_pos]
    linarith
  have h1 : 0 < (((k - 1 : ℕ) : ℝ) / (k : ℝ)) := div_pos hkm1_pos hk_pos
  have h2 : 0 < 1 - 1 / (2 * (d : ℝ) * ((k - 1 : ℕ) : ℝ)) := by linarith
  have hprod : 0 < 1 - (1 + 1 / (2 * (d : ℝ))) / (k : ℝ) := by
    rw [step_factor_eq hd hk]
    exact mul_pos h1 h2
  linarith

/-- One-step power bound: `((k - 1) / k) ^ (d + 1) ≤ (1 - r) ^ d`. -/
lemma step_factor_pow_lower {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) {r : ℝ}
    (hr : r ≤ (1 + 1 / (2 * (d : ℝ))) / (k : ℝ)) :
    (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (d + 1) ≤ (1 - r) ^ d := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_nonneg : 0 ≤ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ d :=
    pow_nonneg (div_nonneg hkm1_pos.le hk_pos.le) d
  have hratio_eq : ((k - 1 : ℕ) : ℝ) / (k : ℝ) = 1 - 1 / (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    field_simp [hk_pos.ne']
  have hbern := bernoulli_step_lower hd hk
  have hstep_pos : 0 < 1 - (1 + 1 / (2 * (d : ℝ))) / (k : ℝ) :=
    step_factor_pos hd hk (le_refl _)
  calc
    (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (d + 1)
        = (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ d * (((k - 1 : ℕ) : ℝ) / (k : ℝ)) := by
            rw [pow_succ]
    _ = (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ d * (1 - 1 / (k : ℝ)) := by
            rw [hratio_eq]
    _ ≤ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ d *
          (1 - 1 / (2 * (d : ℝ) * ((k - 1 : ℕ) : ℝ))) ^ d :=
            mul_le_mul_of_nonneg_left hbern hratio_nonneg
    _ = ((((k - 1 : ℕ) : ℝ) / (k : ℝ)) *
          (1 - 1 / (2 * (d : ℝ) * ((k - 1 : ℕ) : ℝ)))) ^ d := by
            rw [← mul_pow]
    _ = (1 - (1 + 1 / (2 * (d : ℝ))) / (k : ℝ)) ^ d := by
            rw [← step_factor_eq hd hk]
    _ ≤ (1 - r) ^ d :=
            pow_le_pow_left₀ hstep_pos.le (by linarith) d

/-- Main Part III discrete profile estimate for any shift `shift : ℕ` (including `0` and `1`):
if `b j / excess T b j ≤ (1 + 1 / (2 * d)) / (T - j - shift)` for all `1 ≤ j` with
`j + shift + 1 < T`, then for every `shift < i ≤ T - 1`, `normProfile T b i` is positive and
`((i - shift) / (T - 1 - shift)) ^ (d + 1) ≤ (normProfile T b i) ^ d`. -/
theorem normProfile_power_lower {T d shift : ℕ} (hT : 2 ≤ T) (hd : 1 ≤ d) {b : ℕ → ℝ}
    (hratio : ∀ j, 1 ≤ j → j + shift + 1 < T →
      b j / excess T b j ≤ (1 + 1 / (2 * (d : ℝ))) / ((T - j - shift : ℕ) : ℝ))
    {i : ℕ} (hi1 : shift < i) (hi2 : i ≤ T - 1) :
    0 < normProfile T b i ∧
      (((i - shift : ℕ) : ℝ) / ((T - 1 - shift : ℕ) : ℝ)) ^ (d + 1) ≤ (normProfile T b i) ^ d := by
  have hshift : shift < T - 1 := by omega
  have hdown : ∀ m, m ≤ T - 1 - (shift + 1) →
      0 < normProfile T b (T - 1 - m) ∧
        ((((T - 1 - m) - shift : ℕ) : ℝ) / ((T - 1 - shift : ℕ) : ℝ)) ^ (d + 1) ≤
          (normProfile T b (T - 1 - m)) ^ d := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.sub_zero]
      have htop : normProfile T b (T - 1) = 1 := normProfile_top hT b
      have hden_pos : (0 : ℝ) < ((T - 1 - shift : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [htop, div_self hden_pos.ne', one_pow, one_pow]
      exact ⟨zero_lt_one, le_refl 1⟩
    | succ m ih =>
      have hm_prev : m ≤ T - 1 - (shift + 1) := by omega
      obtain ⟨hpos_prev, hpow_prev⟩ := ih hm_prev
      set i' : ℕ := T - 1 - m with hi'_def
      have hi'_ge2 : 2 ≤ i' := by omega
      have hi'_le : i' ≤ T - 1 := by omega
      have hsub_eq : T - 1 - (m + 1) = i' - 1 := by omega
      rw [hsub_eq]
      have hrec : normProfile T b (i' - 1) =
          normProfile T b i' * (1 - b (T - i') / excess T b i') :=
        normProfile_rec b hi'_ge2 hi'_le
      have hsymm : excess T b (T - i') = excess T b i' :=
        excess_symm T b (by omega) hi'_le
      rw [← hsymm] at hrec
      have hj1 : 1 ≤ T - i' := by omega
      have hj2 : (T - i') + shift + 1 < T := by omega
      have hbound := hratio (T - i') hj1 hj2
      have hk_eq : T - (T - i') - shift = i' - shift := by omega
      rw [hk_eq] at hbound
      have hk_ge2 : 2 ≤ i' - shift := by omega
      have hfac_pos : 0 < 1 - b (T - i') / excess T b (T - i') :=
        step_factor_pos hd hk_ge2 hbound
      have hfac_pow :
          ((((i' - shift) - 1 : ℕ) : ℝ) / ((i' - shift : ℕ) : ℝ)) ^ (d + 1) ≤
            (1 - b (T - i') / excess T b (T - i')) ^ d :=
        step_factor_pow_lower hd hk_ge2 hbound
      refine ⟨?_, ?_⟩
      · rw [hrec]
        exact mul_pos hpos_prev hfac_pos
      · rw [hrec, mul_pow]
        have hstep_sub : i' - 1 - shift = i' - shift - 1 := by omega
        have hi'_shift_pos : (0 : ℝ) < ((i' - shift : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hden_pos : (0 : ℝ) < ((T - 1 - shift : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hstep_nonneg :
            0 ≤ ((((i' - shift) - 1 : ℕ) : ℝ) / ((i' - shift : ℕ) : ℝ)) ^ (d + 1) :=
          pow_nonneg (div_nonneg (Nat.cast_nonneg _) hi'_shift_pos.le) (d + 1)
        have hprod_eq :
            (((i' - 1 - shift : ℕ) : ℝ) / ((T - 1 - shift : ℕ) : ℝ)) =
              (((i' - shift : ℕ) : ℝ) / ((T - 1 - shift : ℕ) : ℝ)) *
                ((((i' - shift) - 1 : ℕ) : ℝ) / ((i' - shift : ℕ) : ℝ)) := by
          rw [hstep_sub]
          field_simp [hi'_shift_pos.ne', hden_pos.ne']
          ring
        calc
          (((i' - 1 - shift : ℕ) : ℝ) / ((T - 1 - shift : ℕ) : ℝ)) ^ (d + 1)
              = ((((i' - shift : ℕ) : ℝ) / ((T - 1 - shift : ℕ) : ℝ)) *
                  ((((i' - shift) - 1 : ℕ) : ℝ) / ((i' - shift : ℕ) : ℝ))) ^ (d + 1) := by
                    rw [hprod_eq]
          _ = (((i' - shift : ℕ) : ℝ) / ((T - 1 - shift : ℕ) : ℝ)) ^ (d + 1) *
                ((((i' - shift) - 1 : ℕ) : ℝ) / ((i' - shift : ℕ) : ℝ)) ^ (d + 1) := by
                    rw [mul_pow]
          _ ≤ (normProfile T b i') ^ d *
                (1 - b (T - i') / excess T b (T - i')) ^ d :=
                    mul_le_mul hpow_prev hfac_pow hstep_nonneg (pow_nonneg hpos_prev.le d)
  have hres := hdown (T - 1 - i) (by omega)
  have hi_eq : T - 1 - (T - 1 - i) = i := by omega
  rw [hi_eq] at hres
  exact hres

/-- Positivity projection of `normProfile_power_lower`. -/
theorem normProfile_pos_of_ratio_bound {T d shift : ℕ} (hT : 2 ≤ T) (hd : 1 ≤ d) {b : ℕ → ℝ}
    (hratio : ∀ j, 1 ≤ j → j + shift + 1 < T →
      b j / excess T b j ≤ (1 + 1 / (2 * (d : ℝ))) / ((T - j - shift : ℕ) : ℝ))
    {i : ℕ} (hi1 : shift < i) (hi2 : i ≤ T - 1) :
    0 < normProfile T b i :=
  (normProfile_power_lower hT hd hratio hi1 hi2).1

/-- Power-bound projection of `normProfile_power_lower`. -/
theorem normProfile_pow_ge_of_ratio_bound {T d shift : ℕ} (hT : 2 ≤ T) (hd : 1 ≤ d) {b : ℕ → ℝ}
    (hratio : ∀ j, 1 ≤ j → j + shift + 1 < T →
      b j / excess T b j ≤ (1 + 1 / (2 * (d : ℝ))) / ((T - j - shift : ℕ) : ℝ))
    {i : ℕ} (hi1 : shift < i) (hi2 : i ≤ T - 1) :
    (((i - shift : ℕ) : ℝ) / ((T - 1 - shift : ℕ) : ℝ)) ^ (d + 1) ≤ (normProfile T b i) ^ d :=
  (normProfile_power_lower hT hd hratio hi1 hi2).2

/-- Specialization of `normProfile_power_lower` to `shift = 0`. -/
theorem normProfile_power_lower_zero {T d : ℕ} (hT : 2 ≤ T) (hd : 1 ≤ d) {b : ℕ → ℝ}
    (hratio : ∀ j, 1 ≤ j → j + 1 < T →
      b j / excess T b j ≤ (1 + 1 / (2 * (d : ℝ))) / ((T - j : ℕ) : ℝ))
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ T - 1) :
    0 < normProfile T b i ∧
      ((i : ℝ) / ((T - 1 : ℕ) : ℝ)) ^ (d + 1) ≤ (normProfile T b i) ^ d := by
  have h := normProfile_power_lower (shift := 0) hT hd
    (fun j hj1 hj2 => by simpa using hratio j hj1 (by omega))
    (i := i) (by omega) hi2
  simpa using h

/-- Specialization of `normProfile_power_lower` to `shift = 1`. -/
theorem normProfile_power_lower_one {T d : ℕ} (hT : 2 ≤ T) (hd : 1 ≤ d) {b : ℕ → ℝ}
    (hratio : ∀ j, 1 ≤ j → j + 2 < T →
      b j / excess T b j ≤ (1 + 1 / (2 * (d : ℝ))) / ((T - j - 1 : ℕ) : ℝ))
    {i : ℕ} (hi1 : 2 ≤ i) (hi2 : i ≤ T - 1) :
    0 < normProfile T b i ∧
      (((i - 1 : ℕ) : ℝ) / ((T - 2 : ℕ) : ℝ)) ^ (d + 1) ≤ (normProfile T b i) ^ d := by
  have h := normProfile_power_lower (shift := 1) hT hd
    (fun j hj1 hj2 => hratio j hj1 (by omega))
    (i := i) (by omega) hi2
  have hsub : T - 1 - 1 = T - 2 := by omega
  rwa [hsub] at h

end RulerScaling

#print axioms RulerScaling.normProfile_power_lower
#print axioms RulerScaling.normProfile_power_lower_one
