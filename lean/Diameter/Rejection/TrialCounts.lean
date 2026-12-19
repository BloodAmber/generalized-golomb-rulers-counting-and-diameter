import Diameter.Rejection.ComplementBand

namespace Sharpness

open Adjacency Filter

def active (K i : ℕ) : Bool := decide (K ≤ 4*i ∧ 3*i ≤ K)

private lemma inventoryList_length_eq_sum (f : ℕ → ℕ) :
    ∀ B : ℕ, (inventoryList f B).length = ∑ i ∈ Finset.Icc 1 B, f i
  | 0 => by simp [inventoryList]
  | B + 1 => by
    simp only [inventoryList, List.length_append, List.length_replicate,
      inventoryList_length_eq_sum f B, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le B))]

private lemma inventoryList_countP_eq_sum (f : ℕ → ℕ) (p : ℕ → Bool) :
    ∀ B : ℕ, (inventoryList f B).countP p = ∑ i ∈ Finset.Icc 1 B, if p i then f i else 0
  | 0 => by simp [inventoryList]
  | B + 1 => by
    simp only [inventoryList, List.countP_append, List.countP_replicate,
      inventoryList_countP_eq_sum f p B,
      Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le B))]

theorem trial_counts {f : ℕ → ℕ} {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Superlinear.Growth f p c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ K : ℕ in atTop,
      ((inventoryList f K).length:ℝ) ≤ C*K*(K:ℝ)^p ∧ ((f (K+1)+1:ℕ):ℝ) ≤ C*(K:ℝ)^p := by
  refine ⟨3 * c, by positivity, ?_⟩
  have hp0 : 0 < p := by linarith
  have hhi := hf.eventually (gt_mem_nhds (show c < 2 * c by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hhi
  set J : ℕ := max N 1
  set M : ℝ := ∑ i ∈ Finset.range J, (f i : ℝ)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hshift := (RulerScaling.shifted_power hf 1).eventually
    (gt_mem_nhds (show c < 2 * c by linarith))
  have hgrow : Tendsto (fun K : ℕ => (K : ℝ) ^ p) atTop atTop :=
    (tendsto_rpow_atTop hp0).comp tendsto_natCast_atTop_atTop
  have hM_ev : ∀ᶠ K : ℕ in atTop, M / c ≤ (K : ℝ) ^ p :=
    hgrow.eventually (eventually_ge_atTop (M / c))
  have h1_ev : ∀ᶠ K : ℕ in atTop, 1 / c ≤ (K : ℝ) ^ p :=
    hgrow.eventually (eventually_ge_atTop (1 / c))
  filter_upwards [eventually_ge_atTop 1, hshift, hM_ev, h1_ev] with K hK1 hsK hMK h1K
  have hKpos : (0 : ℝ) < (K : ℝ) ^ p := by positivity
  have hMle : M ≤ c * (K : ℝ) ^ p := by
    have := (div_le_iff₀ hc).mp hMK
    linarith
  have h1le : (1 : ℝ) ≤ c * (K : ℝ) ^ p := by
    have := (div_le_iff₀ hc).mp h1K
    linarith
  constructor
  · rw [inventoryList_length_eq_sum]
    push_cast
    have hterm : ∀ i ∈ Finset.Icc 1 K, (f i : ℝ) ≤ 3 * c * (K : ℝ) ^ p := by
      intro i hi
      obtain ⟨hi1, hiK⟩ := Finset.mem_Icc.mp hi
      by_cases hiJ : J ≤ i
      · have hiN : N ≤ i := le_trans (le_max_left _ _) hiJ
        have hipos : (0 : ℝ) < (i : ℝ) ^ p := by positivity
        have hfi : (f i : ℝ) ≤ 2 * c * (i : ℝ) ^ p :=
          ((div_lt_iff₀ hipos).mp (hN i hiN)).le
        have hpow : (i : ℝ) ^ p ≤ (K : ℝ) ^ p :=
          Real.rpow_le_rpow (Nat.cast_nonneg i) (Nat.cast_le.mpr hiK) hp0.le
        have h2c : 2 * c * (i : ℝ) ^ p ≤ 2 * c * (K : ℝ) ^ p :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        linarith [mul_nonneg hc.le hKpos.le]
      · have hi_lt : i < J := Nat.lt_of_not_le hiJ
        have hleM : (f i : ℝ) ≤ M :=
          Finset.single_le_sum (f := fun k => (f k : ℝ))
            (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr hi_lt)
        linarith [mul_nonneg hc.le hKpos.le]
    calc
      ∑ i ∈ Finset.Icc 1 K, (f i : ℝ)
          ≤ ∑ _i ∈ Finset.Icc 1 K, (3 * c * (K : ℝ) ^ p) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 1 K).card : ℝ) * (3 * c * (K : ℝ) ^ p) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (3 * c) * (K : ℝ) * (K : ℝ) ^ p := by
          rw [Nat.card_Icc]
          have : K + 1 - 1 = K := by omega
          rw [this]
          ring
  · have hfk : (f (K + 1) : ℝ) ≤ 2 * c * (K : ℝ) ^ p :=
      ((div_lt_iff₀ hKpos).mp hsK).le
    push_cast
    linarith

theorem trial_lower {K : ℕ} {f : ℕ → ℕ} {u : ℝ} (hK : 156 ≤ K) (hu : 0 ≤ u)
    (h : ∀ i, middle K i → u ≤ (f i:ℝ)) :
    (K:ℝ)/13*u ≤ ((inventoryList f K).countP (active K):ℝ) := by
  rw [inventoryList_countP_eq_sum]
  set a : ℕ := (K + 3) / 4
  set b : ℕ := K / 3
  have hsub : Finset.Icc a b ⊆ Finset.Icc 1 K := by
    intro i hi
    obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum1 :
      ∑ i ∈ Finset.Icc a b, (if active K i then (f i : ℝ) else 0) ≤
      ∑ i ∈ Finset.Icc 1 K, (if active K i then (f i : ℝ) else 0) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro i _ _
    split_ifs <;> positivity
  have hsum2 :
      ∑ _i ∈ Finset.Icc a b, u ≤
      ∑ i ∈ Finset.Icc a b, (if active K i then (f i : ℝ) else 0) := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hi
    have hmid : middle K i := ⟨by omega, by omega⟩
    have hact : active K i = true := by
      simp [active, hmid.1, hmid.2]
    rw [if_pos hact]
    exact h i hmid
  have hcard_nat : K ≤ 13 * (Finset.Icc a b).card := by
    rw [Nat.card_Icc]
    omega
  have hcard : (K : ℝ) / 13 ≤ ((Finset.Icc a b).card : ℝ) := by
    have hcard' : (K : ℝ) ≤ 13 * ((Finset.Icc a b).card : ℝ) := by exact_mod_cast hcard_nat
    linarith
  have hcast :
      ((∑ i ∈ Finset.Icc 1 K, if active K i then f i else 0 : ℕ) : ℝ) =
      ∑ i ∈ Finset.Icc 1 K, (if active K i then (f i : ℝ) else 0) := by
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  rw [hcast]
  calc
    (K : ℝ) / 13 * u ≤ ((Finset.Icc a b).card : ℝ) * u :=
      mul_le_mul_of_nonneg_right hcard hu
    _ = ∑ _i ∈ Finset.Icc a b, u := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.Icc a b, (if active K i then (f i : ℝ) else 0) := hsum2
    _ ≤ ∑ i ∈ Finset.Icc 1 K, (if active K i then (f i : ℝ) else 0) := hsum1

#print axioms trial_counts
#print axioms trial_lower

end Sharpness
