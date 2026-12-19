import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace RulerScaling

open Filter Topology Real

lemma shifted_power {f : ℕ → ℝ} {p c : ℝ}
    (hf : Tendsto (fun i : ℕ => f i / (i : ℝ) ^ p) atTop (𝓝 c)) (s : ℕ) :
    Tendsto (fun j : ℕ => f (j + s) / (j : ℝ) ^ p) atTop (𝓝 c) := by
  have h1 : Tendsto (fun j : ℕ => f (j + s) / ((j + s : ℕ) : ℝ) ^ p) atTop (𝓝 c) :=
    hf.comp (tendsto_add_atTop_nat s)
  have hratio : Tendsto (fun j : ℕ => ((j + s : ℕ) : ℝ) / (j : ℝ)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun j : ℕ => 1 + (s : ℝ) / (j : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hj0]
  have hpow : Tendsto (fun j : ℕ => (((j + s : ℕ) : ℝ) / (j : ℝ)) ^ p) atTop (𝓝 1) := by
    have hexp : Tendsto
        (fun j : ℕ => exp (log (((j + s : ℕ) : ℝ) / (j : ℝ)) * p)) atTop (𝓝 1) := by
      simpa [log_one, zero_mul, exp_zero] using
        (Real.continuous_exp.tendsto _).comp ((hratio.log one_ne_zero).mul_const p)
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hjs_pos : (0 : ℝ) < ((j + s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (rpow_def_of_pos (div_pos hjs_pos hj_pos) p).symm
  have hmul : Tendsto
      (fun j : ℕ => (f (j + s) / ((j + s : ℕ) : ℝ) ^ p) * (((j + s : ℕ) : ℝ) / (j : ℝ)) ^ p)
      atTop (𝓝 c) := by
    simpa [mul_one] using h1.mul hpow
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hjs_pos : (0 : ℝ) < ((j + s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_rpow (le_of_lt hjs_pos) (le_of_lt hj_pos) p]
  have hjs_rpow : ((j + s : ℕ) : ℝ) ^ p ≠ 0 := ne_of_gt (rpow_pos_of_pos hjs_pos p)
  field_simp [hjs_rpow]

lemma power_envelope {f : ℕ → ℝ} {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => f i / (i : ℝ) ^ p) atTop (𝓝 c))
    (s : ℕ) {η : ℝ} (hη : 0 < η) (hsmall : η < 1) :
    ∀ᶠ l : ℕ in atTop,
      (∀ j : ℕ, 1 ≤ j → j ≤ l → f (j + s) ≤ (1 + η) * c * (l : ℝ) ^ (p - 1) * j) ∧
      (∀ j : ℕ, l ≤ j → (1 - η) * c * (l : ℝ) ^ (p - 1) * j ≤ f (j + s)) := by
  have hlim := shifted_power hf s
  have hmem : Set.Icc ((1 - η) * c) ((1 + η) * c) ∈ 𝓝 c :=
    Icc_mem_nhds (by nlinarith) (by nlinarith)
  have hev : ∀ᶠ j : ℕ in atTop,
      (1 - η) * c ≤ f (j + s) / (j : ℝ) ^ p ∧ f (j + s) / (j : ℝ) ^ p ≤ (1 + η) * c :=
    hlim.eventually hmem
  rw [Filter.eventually_atTop] at hev
  obtain ⟨J₀, hJ₀⟩ := hev
  set J : ℕ := max J₀ 1
  have hJ_ge : ∀ j : ℕ, J ≤ j →
      (1 - η) * c * (j : ℝ) ^ p ≤ f (j + s) ∧ f (j + s) ≤ (1 + η) * c * (j : ℝ) ^ p := by
    intro j hj
    have hjJ₀ : J₀ ≤ j := le_trans (le_max_left _ _) hj
    have hj1 : 1 ≤ j := le_trans (le_max_right _ _) hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hjp_pos : (0 : ℝ) < (j : ℝ) ^ p := rpow_pos_of_pos hj_pos p
    obtain ⟨hlo, hhi⟩ := hJ₀ j hjJ₀
    exact ⟨(le_div_iff₀ hjp_pos).mp hlo, (div_le_iff₀ hjp_pos).mp hhi⟩
  set M : ℝ := ∑ k ∈ Finset.range J, |f (k + s)|
  have hp1 : 0 < p - 1 := by linarith
  have hc1 : 0 < (1 + η) * c := by nlinarith
  have hc2 : 0 < (1 - η) * c := by nlinarith
  have hgrow : Tendsto (fun l : ℕ => (l : ℝ) ^ (p - 1)) atTop atTop :=
    (tendsto_rpow_atTop hp1).comp tendsto_natCast_atTop_atTop
  have hL_ev : ∀ᶠ l : ℕ in atTop, M / ((1 + η) * c) ≤ (l : ℝ) ^ (p - 1) :=
    hgrow.eventually (eventually_ge_atTop (M / ((1 + η) * c)))
  rw [Filter.eventually_atTop] at hL_ev
  obtain ⟨L, hL⟩ := hL_ev
  filter_upwards [eventually_ge_atTop (max J L)] with l hl
  have hlJ : J ≤ l := le_trans (le_max_left _ _) hl
  have hlL : L ≤ l := le_trans (le_max_right _ _) hl
  have hl1 : 1 ≤ l := le_trans (le_max_right J₀ 1) hlJ
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · intro j hj1 hjl
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    by_cases hjJ : J ≤ j
    · have hhi : f (j + s) ≤ (1 + η) * c * (j : ℝ) ^ p := (hJ_ge j hjJ).2
      have hpow_eq : (j : ℝ) ^ p = (j : ℝ) ^ (p - 1) * (j : ℝ) := by
        calc (j : ℝ) ^ p = (j : ℝ) ^ ((p - 1) + 1) := by ring_nf
          _ = (j : ℝ) ^ (p - 1) * (j : ℝ) ^ (1 : ℝ) := rpow_add hj_pos (p - 1) 1
          _ = (j : ℝ) ^ (p - 1) * (j : ℝ) := by rw [rpow_one]
      have hpow_le : (j : ℝ) ^ (p - 1) ≤ (l : ℝ) ^ (p - 1) :=
        rpow_le_rpow (le_of_lt hj_pos) (Nat.cast_le.mpr hjl) (le_of_lt hp1)
      calc f (j + s) ≤ (1 + η) * c * (j : ℝ) ^ p := hhi
        _ = (1 + η) * c * (j : ℝ) ^ (p - 1) * (j : ℝ) := by rw [hpow_eq]; ring
        _ ≤ (1 + η) * c * (l : ℝ) ^ (p - 1) * (j : ℝ) := by
          gcongr
    · have hj_lt : j < J := Nat.lt_of_not_le hjJ
      have hleM : f (j + s) ≤ M := by
        calc f (j + s) ≤ |f (j + s)| := le_abs_self _
          _ ≤ ∑ k ∈ Finset.range J, |f (k + s)| :=
            Finset.single_le_sum (f := fun k => |f (k + s)|)
              (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hj_lt)
      have hM_le : M ≤ (1 + η) * c * (l : ℝ) ^ (p - 1) :=
        (div_le_iff₀ hc1).mp (hL l hlL) |>.trans_eq (mul_comm _ _)
      have h1_le_j : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have hnonneg : 0 ≤ (1 + η) * c * (l : ℝ) ^ (p - 1) :=
        mul_nonneg (le_of_lt hc1) (le_of_lt (rpow_pos_of_pos hl_pos (p - 1)))
      calc f (j + s) ≤ M := hleM
        _ ≤ (1 + η) * c * (l : ℝ) ^ (p - 1) := hM_le
        _ = (1 + η) * c * (l : ℝ) ^ (p - 1) * 1 := (mul_one _).symm
        _ ≤ (1 + η) * c * (l : ℝ) ^ (p - 1) * (j : ℝ) :=
          mul_le_mul_of_nonneg_left h1_le_j hnonneg
  · intro j hlj
    have hjJ : J ≤ j := le_trans hlJ hlj
    have hj1 : 1 ≤ j := le_trans hl1 hlj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlo : (1 - η) * c * (j : ℝ) ^ p ≤ f (j + s) := (hJ_ge j hjJ).1
    have hpow_eq : (j : ℝ) ^ p = (j : ℝ) ^ (p - 1) * (j : ℝ) := by
      calc (j : ℝ) ^ p = (j : ℝ) ^ ((p - 1) + 1) := by ring_nf
        _ = (j : ℝ) ^ (p - 1) * (j : ℝ) ^ (1 : ℝ) := rpow_add hj_pos (p - 1) 1
        _ = (j : ℝ) ^ (p - 1) * (j : ℝ) := by rw [rpow_one]
    have hpow_le : (l : ℝ) ^ (p - 1) ≤ (j : ℝ) ^ (p - 1) :=
      rpow_le_rpow (le_of_lt hl_pos) (Nat.cast_le.mpr hlj) (le_of_lt hp1)
    calc (1 - η) * c * (l : ℝ) ^ (p - 1) * (j : ℝ)
        ≤ (1 - η) * c * (j : ℝ) ^ (p - 1) * (j : ℝ) := by gcongr
      _ = (1 - η) * c * (j : ℝ) ^ p := by rw [hpow_eq]; ring
      _ ≤ f (j + s) := hlo

end RulerScaling

#print axioms RulerScaling.shifted_power
#print axioms RulerScaling.power_envelope
