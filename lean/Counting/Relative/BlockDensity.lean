import Counting.Relative.FineOrbits

namespace RulerInterval.Relative.Fine
open Greedy Marks Layers Real Filter Layers.Scale

theorem block_density {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, 0 < w → (w : ℝ) ≤ δ / (2 + δ) * n →
      ∃ m : ℕ, (m : ℝ) * layer 1 n ≤ (3 / 2 + δ) * w ∧
        ∀ A ∈ sets n lmCap, A.card < n / w * (m + 1) := by
  have h := layer_limit one_pos
  filter_upwards [h.eventually (eventually_ge_atTop 1),
    (tendsto_natCast_atTop_atTop.comp h).eventually (eventually_ge_atTop (48 / δ + 24))]
    with n hk hK
  let K := layer 1 n
  change 1 ≤ K at hk
  change 48 / δ + 24 ≤ (K : ℝ) at hK
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (Nat.succ_le_iff.mp hk)
  have hn : (K : ℝ) ^ 3 ≤ 3 * n := by
    have hb : 1 * (K : ℝ) ^ 3 / 3 ≤ n := (layer_bracket one_pos n).1
    linarith
  intro w hw hwn
  have hwpos : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have h2d : 0 < 2 + δ := by linarith
  have hnw_le : (w : ℝ) < n := by
    have h1 : δ / (2 + δ) < 1 := (div_lt_one h2d).mpr (by linarith)
    have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hn_pos : (0 : ℝ) < n := by
      by_contra hle
      push_neg at hle
      have : (n : ℝ) = 0 := le_antisymm hle hn_nonneg
      rw [this, mul_zero] at hwn
      linarith
    exact hwn.trans_lt (by nlinarith)
  have hw_le_n : w ≤ n := by
    exact_mod_cast hnw_le.le
  let q := n / w
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hw).mpr (by simpa using hw_le_n)
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hq)
  have hdiv_lt : (n : ℝ) < ((q : ℝ) + 1) * w := by
    have h1 : n < (q + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self q)
    exact_mod_cast h1
  have hnq : (n : ℝ) / (q : ℝ) ≤ (1 + δ / 2) * w := by
    rw [div_le_iff₀ hqpos]
    have hmul : (w : ℝ) * (2 + δ) ≤ δ * n := by
      have := (le_div_iff₀ h2d).mp (by
        have h1 : (w : ℝ) ≤ δ * n / (2 + δ) := by
          simpa [div_mul_eq_mul_div] using hwn
        exact h1)
      linarith
    have h2 : 2 * (n : ℝ) ≤ (2 + δ) * ((n : ℝ) - w) := by linarith
    have h3 : (n : ℝ) - w ≤ (q : ℝ) * w := by linarith
    nlinarith
  let x : ℝ := ((K : ℝ) ^ 2 / 2 + 4 * K) / (q : ℝ)
  let m : ℕ := ⌊x⌋₊
  refine ⟨m, ?_, ?_⟩
  · have hm_le : (m : ℝ) ≤ x := Nat.floor_le (by positivity)
    have hstep1 : (m : ℝ) * K ≤ ((K : ℝ) ^ 3 / 2 + 4 * (K : ℝ) ^ 2) / (q : ℝ) := by
      calc
        (m : ℝ) * K ≤ x * K := mul_le_mul_of_nonneg_right hm_le hKpos.le
        _ = ((K : ℝ) ^ 3 / 2 + 4 * (K : ℝ) ^ 2) / (q : ℝ) := by
          dsimp [x]; ring
    have hstep2 : ((K : ℝ) ^ 3 / 2 + 4 * (K : ℝ) ^ 2) / (q : ℝ) ≤
        (3 / 2 + 12 / (K : ℝ)) * ((n : ℝ) / (q : ℝ)) := by
      have hfactor : (K : ℝ) ^ 3 / 2 + 4 * (K : ℝ) ^ 2 =
          (K : ℝ) ^ 3 * (1 / 2 + 4 / (K : ℝ)) := by
        field_simp [hKpos.ne']
        ring
      rw [hfactor]
      have hcoef_nonneg : 0 ≤ 1 / 2 + 4 / (K : ℝ) := by positivity
      have h1 : (K : ℝ) ^ 3 * (1 / 2 + 4 / (K : ℝ)) ≤
          (3 * (n : ℝ)) * (1 / 2 + 4 / (K : ℝ)) :=
        mul_le_mul_of_nonneg_right hn hcoef_nonneg
      have h2 : (K : ℝ) ^ 3 * (1 / 2 + 4 / (K : ℝ)) / (q : ℝ) ≤
          (3 * (n : ℝ)) * (1 / 2 + 4 / (K : ℝ)) / (q : ℝ) :=
        div_le_div_of_nonneg_right h1 hqpos.le
      calc
        _ ≤ (3 * (n : ℝ)) * (1 / 2 + 4 / (K : ℝ)) / (q : ℝ) := h2
        _ = (3 / 2 + 12 / (K : ℝ)) * ((n : ℝ) / (q : ℝ)) := by ring
    have hstep3 : (3 / 2 + 12 / (K : ℝ)) * ((n : ℝ) / (q : ℝ)) ≤
        (3 / 2 + 12 / (K : ℝ)) * ((1 + δ / 2) * w) :=
      mul_le_mul_of_nonneg_left hnq (by positivity)
    have hstep4 : (3 / 2 + 12 / (K : ℝ)) * (1 + δ / 2) ≤ 3 / 2 + δ := by
      have hKmul : 12 * (1 + δ / 2) ≤ δ / 4 * (K : ℝ) := by
        have h48 : 48 + 24 * δ ≤ δ * (K : ℝ) := by
          have := mul_le_mul_of_nonneg_left hK hd.le
          have hcancel : δ * (48 / δ + 24) = 48 + 24 * δ := by
            field_simp [hd.ne']
          linarith
        linarith
      have hdiv : 12 / (K : ℝ) * (1 + δ / 2) ≤ δ / 4 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hKpos]
        linarith
      linarith
    calc
      (m : ℝ) * K ≤ (3 / 2 + 12 / (K : ℝ)) * ((1 + δ / 2) * w) :=
        (hstep1.trans hstep2).trans hstep3
      _ = (3 / 2 + 12 / (K : ℝ)) * (1 + δ / 2) * w := by ring
      _ ≤ (3 / 2 + δ) * w := mul_le_mul_of_nonneg_right hstep4 hwpos.le
  · intro A hA
    have hh := cut_size (n := n) hk (le_refl _) ((cut_sandwich hk (le_refl _)).1 hA)
    change (A.card : ℝ) ≤ (K : ℝ) ^ 2 / 2 + 4 * K at hh
    have hlt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
    have hlt' : (K : ℝ) ^ 2 / 2 + 4 * K < (q : ℝ) * ((m : ℝ) + 1) := by
      have := (div_lt_iff₀ hqpos).mp hlt
      linarith
    have hcard : (A.card : ℝ) < (q : ℝ) * ((m : ℝ) + 1) := hh.trans_lt hlt'
    exact_mod_cast hcard

end RulerInterval.Relative.Fine
