import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Finite Symmetric Scaling Identity on Threshold Graphs

Formalization of the finite symmetric scaling construction, existence, uniqueness,
and threshold-graph characterization from `superlinear.md`, Section 2.

Given a threshold `T ≥ 2` (alphabet `{1, ..., T - 1}`) and a nonnegative inventory
`b : ℕ → ℝ`, let
- `M = ∑_{j=1}^{T-1} b j`,
- `S i = ∑_{j=1}^i b j`,
- `G i = M - S (i - 1) - S (T - i - 1)` for `1 ≤ i ≤ T - 1`.

Under the positivity hypotheses `G i > 0` for `1 ≤ i ≤ T - 1` and `b i < G i` for
`1 ≤ i < T - 1`, we construct:
- the normalized profile `h i = ∏_{j=1}^{T-i-1} (1 - b j / G j)` satisfying the
  downward recurrence `h (T - 1) = 1` and `h (i - 1) = h i * (1 - b (T - i) / G i)`,
- the positive scale factor `A = √(G 1 / h 1)`,
- tail masses `H i = A * h i` and letter masses `a i = b i / H i ≥ 0`,

and prove:
1. `H i = ∑_{j=T-i}^{T-1} a j = ∑_{j=1}^{T-1} 1_{i+j ≥ T} a j` and `A = H (T - 1) = ∑_{j=1}^{T-1} a j`,
2. `a i * H i = b i` and `H i * H (T - i) = G i`,
3. `h i = H i / A`, `h i ≥ G i / A^2`, `A * a i = b i / h i`, and `a i / A = h (T - i) - h (T - i - 1)`,
4. Uniqueness and a necessary-and-sufficient characterization of positive-tail symmetric scalings,
5. Symmetric threshold-graph matrix sums and detailed balance for `P i j = 1_{i+j ≥ T} a j / H i`.
-/

namespace RulerScaling

open Finset

section Definitions

/-- Prefix sum `S i = ∑_{j=1}^i b j` (with `S 0 = 0`). -/
def prefixSum (b : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 i, b j

/-- Total mass `M = ∑_{j=1}^{T-1} b j`. -/
def totalMass (T : ℕ) (b : ℕ → ℝ) : ℝ :=
  prefixSum b (T - 1)

/-- Symmetric excess `G i = M - S (i - 1) - S (T - i - 1)`. -/
def excess (T : ℕ) (b : ℕ → ℝ) (i : ℕ) : ℝ :=
  totalMass T b - prefixSum b (i - 1) - prefixSum b (T - i - 1)

/-- Normalized profile `h i = ∏_{j=1}^{T-i-1} (1 - b j / G j)` for `i ≥ 1`, and `h 0 = 0`. -/
noncomputable def normProfile (T : ℕ) (b : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else ∏ j ∈ Icc 1 (T - i - 1), (1 - b j / excess T b j)

/-- Positive scale factor `A = √(G 1 / h 1)`. -/
noncomputable def scaleFactor (T : ℕ) (b : ℕ → ℝ) : ℝ :=
  Real.sqrt (excess T b 1 / normProfile T b 1)

/-- Tail masses `H i = A * h i`. -/
noncomputable def tailMass (T : ℕ) (b : ℕ → ℝ) (i : ℕ) : ℝ :=
  scaleFactor T b * normProfile T b i

/-- Letter masses `a i = b i / H i` on `{1, ..., T - 1}`, and `0` elsewhere. -/
noncomputable def letterMass (T : ℕ) (b : ℕ → ℝ) (i : ℕ) : ℝ :=
  if 1 ≤ i ∧ i ≤ T - 1 then b i / tailMass T b i else 0

end Definitions

/-! ### Prefix sums and excess identities -/

section Excess

lemma prefixSum_zero (b : ℕ → ℝ) : prefixSum b 0 = 0 := by
  simp [prefixSum]

lemma prefixSum_succ (b : ℕ → ℝ) (i : ℕ) :
    prefixSum b (i + 1) = prefixSum b i + b (i + 1) := by
  unfold prefixSum
  have h1 : Icc 1 (i + 1) = insert (i + 1) (Icc 1 i) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  have h2 : i + 1 ∉ Icc 1 i := by
    simp only [mem_Icc]
    omega
  rw [h1, sum_insert h2, add_comm]

lemma prefixSum_sub_prev (b : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) :
    prefixSum b i - prefixSum b (i - 1) = b i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [prefixSum_succ]
  simp

lemma prefixSum_eq_sum_sub (b : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    ∑ j ∈ Icc (m + 1) n, b j = prefixSum b n - prefixSum b m := by
  unfold prefixSum
  have hdisj : Disjoint (Icc 1 m) (Icc (m + 1) n) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_Icc] at hx1 hx2
    omega
  have hunion : Icc 1 m ∪ Icc (m + 1) n = Icc 1 n := by
    ext x
    simp only [mem_union, mem_Icc]
    omega
  have hsum : ∑ j ∈ Icc 1 m, b j + ∑ j ∈ Icc (m + 1) n, b j = ∑ j ∈ Icc 1 n, b j := by
    rw [← sum_union hdisj, hunion]
  linarith

lemma excess_symm (T : ℕ) (b : ℕ → ℝ) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ T - 1) :
    excess T b (T - i) = excess T b i := by
  unfold excess
  have hsub : T - (T - i) = i := by omega
  rw [hsub]
  ring

lemma excess_one {T : ℕ} (hT : 2 ≤ T) (b : ℕ → ℝ) :
    excess T b 1 = b (T - 1) := by
  unfold excess totalMass
  have h1 : T - 1 - 1 = (T - 1) - 1 := rfl
  rw [show (1 : ℕ) - 1 = 0 by omega, prefixSum_zero, sub_zero]
  exact prefixSum_sub_prev b (by omega)

lemma excess_top {T : ℕ} (hT : 2 ≤ T) (b : ℕ → ℝ) :
    excess T b (T - 1) = b (T - 1) := by
  have h := excess_symm T b (i := 1) (by omega) (by omega)
  rw [h, excess_one hT]

/-- Key algebraic identity: `G i - b (T - i) = G (i - 1) - b (i - 1)` for `2 ≤ i ≤ T - 1`. -/
lemma excess_diff_identity {T : ℕ} (b : ℕ → ℝ) {i : ℕ} (hi1 : 2 ≤ i) (hi2 : i ≤ T - 1) :
    excess T b i - b (T - i) = excess T b (i - 1) - b (i - 1) := by
  unfold excess
  have h1 : prefixSum b (T - i) = prefixSum b (T - i - 1) + b (T - i) := by
    have := prefixSum_sub_prev b (i := T - i) (by omega)
    linarith
  have h2 : prefixSum b (i - 1) = prefixSum b (i - 2) + b (i - 1) := by
    have := prefixSum_sub_prev b (i := i - 1) (by omega)
    have hsub : i - 1 - 1 = i - 2 := by omega
    rw [hsub] at this
    linarith
  have h3 : T - (i - 1) - 1 = T - i := by omega
  have h4 : i - 1 - 1 = i - 2 := by omega
  rw [h3, h4, h1, h2]
  ring

/-- Threshold-graph interpretation of `G i`: compatible neighbor weight minus smaller-index weight. -/
lemma excess_eq_threshold_diff {T : ℕ} (b : ℕ → ℝ) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ T - 1) :
    excess T b i =
      (∑ j ∈ Icc 1 (T - 1), if T ≤ i + j then b j else 0) - prefixSum b (i - 1) := by
  have hfilt :
      (∑ j ∈ Icc 1 (T - 1), if T ≤ i + j then b j else 0) =
        ∑ j ∈ Icc (T - i) (T - 1), b j := by
    rw [← sum_filter]
    congr 1
    ext j
    simp only [mem_filter, mem_Icc]
    omega
  rw [hfilt]
  have htail : ∑ j ∈ Icc (T - i) (T - 1), b j = totalMass T b - prefixSum b (T - i - 1) := by
    have hle : T - i - 1 ≤ T - 1 := by omega
    have hadd : T - i - 1 + 1 = T - i := by omega
    have := prefixSum_eq_sum_sub b hle
    rw [hadd] at this
    exact this
  rw [htail]
  unfold excess
  ring

end Excess

/-! ### Normalized profile `h i` and product recurrence -/

section NormProfile

lemma normProfile_zero (T : ℕ) (b : ℕ → ℝ) : normProfile T b 0 = 0 := by
  simp [normProfile]

lemma normProfile_eq_prod (T : ℕ) (b : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) :
    normProfile T b i = ∏ j ∈ Icc 1 (T - i - 1), (1 - b j / excess T b j) := by
  unfold normProfile
  have hne : i ≠ 0 := by omega
  simp [hne]

lemma normProfile_top {T : ℕ} (hT : 2 ≤ T) (b : ℕ → ℝ) :
    normProfile T b (T - 1) = 1 := by
  rw [normProfile_eq_prod T b (by omega)]
  have h0 : T - (T - 1) - 1 = 0 := by omega
  rw [h0]
  simp

lemma normProfile_pos {T : ℕ} {b : ℕ → ℝ}
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i)
    {i : ℕ} (hi1 : 1 ≤ i) (_hi2 : i ≤ T - 1) :
    0 < normProfile T b i := by
  rw [normProfile_eq_prod T b hi1]
  apply Finset.prod_pos
  intro j hj
  simp only [mem_Icc] at hj
  have hj1 : 1 ≤ j := hj.1
  have hj2 : j < T - 1 := by omega
  have hGj : 0 < excess T b j := hG j hj1 (by omega)
  have hGbj : b j < excess T b j := hGb j hj1 hj2
  have hdiv : b j / excess T b j < 1 := (div_lt_one hGj).mpr hGbj
  linarith

lemma normProfile_le_one {T : ℕ} {b : ℕ → ℝ}
    (hb : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 ≤ b i)
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ T - 1) :
    normProfile T b i ≤ 1 := by
  rw [normProfile_eq_prod T b hi1]
  apply Finset.prod_le_one
  · intro j hj
    simp only [mem_Icc] at hj
    have hGj : 0 < excess T b j := hG j hj.1 (by omega)
    have hGbj : b j < excess T b j := hGb j hj.1 (by omega)
    have hdiv : b j / excess T b j < 1 := (div_lt_one hGj).mpr hGbj
    linarith
  · intro j hj
    simp only [mem_Icc] at hj
    have hbj : 0 ≤ b j := hb j hj.1 (by omega)
    have hGj : 0 < excess T b j := hG j hj.1 (by omega)
    have hdiv : 0 ≤ b j / excess T b j := div_nonneg hbj hGj.le
    linarith

/-- Downward recurrence: `h (i - 1) = h i * (1 - b (T - i) / G i)` for `2 ≤ i ≤ T - 1`. -/
lemma normProfile_rec {T : ℕ} (b : ℕ → ℝ) {i : ℕ} (hi1 : 2 ≤ i) (hi2 : i ≤ T - 1) :
    normProfile T b (i - 1) = normProfile T b i * (1 - b (T - i) / excess T b i) := by
  rw [normProfile_eq_prod T b (by omega), normProfile_eq_prod T b (by omega)]
  have hset : Icc 1 (T - (i - 1) - 1) = insert (T - i) (Icc 1 (T - i - 1)) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  have hnotmem : T - i ∉ Icc 1 (T - i - 1) := by
    simp only [mem_Icc]
    omega
  rw [hset, prod_insert hnotmem, mul_comm]
  rw [excess_symm T b (by omega) hi2]

lemma normProfile_div_rec {T : ℕ} {b : ℕ → ℝ}
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i)
    {i : ℕ} (hi1 : 2 ≤ i) (hi2 : i ≤ T - 1) :
    normProfile T b (i - 1) / normProfile T b i = 1 - b (T - i) / excess T b i := by
  have hpos : 0 < normProfile T b i := normProfile_pos hG hGb (by omega) hi2
  rw [normProfile_rec b hi1 hi2, mul_div_cancel_left₀ _ hpos.ne']

lemma normProfile_mono {T : ℕ} {b : ℕ → ℝ}
    (hb : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 ≤ b i)
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ T - 1) :
    normProfile T b (i - 1) ≤ normProfile T b i := by
  by_cases h1 : i = 1
  · subst h1
    rw [show (1 : ℕ) - 1 = 0 by omega, normProfile_zero]
    exact (normProfile_pos hG hGb (by omega) hi2).le
  · have hi2' : 2 ≤ i := by omega
    rw [normProfile_rec b hi2' hi2]
    have hpos : 0 < normProfile T b i := normProfile_pos hG hGb hi1 hi2
    have hbi : 0 ≤ b (T - i) := hb (T - i) (by omega) (by omega)
    have hGi : 0 < excess T b i := hG i hi1 hi2
    have hle : 1 - b (T - i) / excess T b i ≤ 1 := by
      have : 0 ≤ b (T - i) / excess T b i := div_nonneg hbi hGi.le
      linarith
    nlinarith

/-- One-step constancy of `h i * h (T - i) / G i`. -/
lemma normProfile_ratio_step {T : ℕ} {b : ℕ → ℝ}
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i)
    {i : ℕ} (hi1 : 2 ≤ i) (hi2 : i ≤ T - 1) :
    normProfile T b i * normProfile T b (T - i) / excess T b i =
      normProfile T b (i - 1) * normProfile T b (T - (i - 1)) / excess T b (i - 1) := by
  have hrec1 : normProfile T b (i - 1) =
      normProfile T b i * (1 - b (T - i) / excess T b i) :=
    normProfile_rec b hi1 hi2
  have hrec2 : normProfile T b (T - i) =
      normProfile T b (T - (i - 1)) * (1 - b (i - 1) / excess T b (i - 1)) := by
    have h := normProfile_rec (T := T) b (i := T - (i - 1)) (by omega) (by omega)
    have hs1 : T - (i - 1) - 1 = T - i := by omega
    have hs2 : T - (T - (i - 1)) = i - 1 := by omega
    rw [hs1, hs2] at h
    rw [excess_symm T b (i := i - 1) (by omega) (by omega)] at h
    exact h
  have hGi : 0 < excess T b i := hG i (by omega) hi2
  have hGim1 : 0 < excess T b (i - 1) := hG (i - 1) (by omega) (by omega)
  have hdiff : excess T b i - b (T - i) = excess T b (i - 1) - b (i - 1) :=
    excess_diff_identity b hi1 hi2
  have hdiff_pos : 0 < excess T b (i - 1) - b (i - 1) := by
    have := hGb (i - 1) (by omega) (by omega)
    linarith
  have h1 : 1 - b (T - i) / excess T b i = (excess T b i - b (T - i)) / excess T b i := by
    field_simp [hGi.ne']
  have h2 : 1 - b (i - 1) / excess T b (i - 1) =
      (excess T b (i - 1) - b (i - 1)) / excess T b (i - 1) := by
    field_simp [hGim1.ne']
  rw [h1] at hrec1
  rw [h2] at hrec2
  -- Multiply both sides by the positive quantity `excess T b (i - 1) - b (i - 1)`
  apply mul_right_cancel₀ hdiff_pos.ne'
  have lhs_eq :
      normProfile T b i * normProfile T b (T - i) / excess T b i *
        (excess T b (i - 1) - b (i - 1)) =
      normProfile T b (i - 1) * normProfile T b (T - i) := by
    rw [hrec1, hdiff]
    field_simp [hGi.ne']
    ring
  have rhs_eq :
      normProfile T b (i - 1) * normProfile T b (T - (i - 1)) / excess T b (i - 1) *
        (excess T b (i - 1) - b (i - 1)) =
      normProfile T b (i - 1) * normProfile T b (T - i) := by
    rw [hrec2]
    field_simp [hGim1.ne']
    ring
  rw [lhs_eq, rhs_eq]

/-- `h i * h (T - i) / G i` is independent of `i ∈ {1, ..., T - 1}`. -/
lemma normProfile_ratio_const {T : ℕ} (hT : 2 ≤ T) {b : ℕ → ℝ}
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ T - 1) :
    normProfile T b i * normProfile T b (T - i) / excess T b i =
      normProfile T b 1 / excess T b 1 := by
  induction i with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      simp only [zero_add]
      rw [normProfile_top hT, mul_one]
    · have hk1 : 1 ≤ k := by omega
      have hk2 : k ≤ T - 1 := by omega
      rw [normProfile_ratio_step hG hGb (i := k + 1) (by omega) hi2]
      simp only [add_tsub_cancel_right]
      exact ih hk1 hk2

end NormProfile

/-! ### Construction of `A`, `H i`, `a i` and verification of Section 2 identities -/

section ScalingConstruction

lemma scaleFactor_pos {T : ℕ} (hT : 2 ≤ T) {b : ℕ → ℝ}
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i) :
    0 < scaleFactor T b := by
  unfold scaleFactor
  apply Real.sqrt_pos.mpr
  exact div_pos (hG 1 (by omega) (by omega)) (normProfile_pos hG hGb (by omega) (by omega))

lemma scaleFactor_sq {T : ℕ} (hT : 2 ≤ T) {b : ℕ → ℝ}
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i) :
    (scaleFactor T b) ^ 2 = excess T b 1 / normProfile T b 1 := by
  unfold scaleFactor
  have hpos : 0 ≤ excess T b 1 / normProfile T b 1 :=
    (div_pos (hG 1 (by omega) (by omega)) (normProfile_pos hG hGb (by omega) (by omega))).le
  exact Real.sq_sqrt hpos

lemma tailMass_zero (T : ℕ) (b : ℕ → ℝ) : tailMass T b 0 = 0 := by
  simp [tailMass, normProfile_zero]

lemma tailMass_top {T : ℕ} (hT : 2 ≤ T) (b : ℕ → ℝ) :
    tailMass T b (T - 1) = scaleFactor T b := by
  simp [tailMass, normProfile_top hT]

lemma tailMass_pos {T : ℕ} (hT : 2 ≤ T) {b : ℕ → ℝ}
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ T - 1) :
    0 < tailMass T b i := by
  unfold tailMass
  exact mul_pos (scaleFactor_pos hT hG hGb) (normProfile_pos hG hGb hi1 hi2)

lemma tailMass_div_scaleFactor {T : ℕ} (hT : 2 ≤ T) {b : ℕ → ℝ}
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i)
    (i : ℕ) :
    tailMass T b i / scaleFactor T b = normProfile T b i := by
  unfold tailMass
  exact mul_div_cancel_left₀ _ (scaleFactor_pos hT hG hGb).ne'

/-- Symmetric product identity: `H i * H (T - i) = G i`. -/
theorem tailMass_mul_symm {T : ℕ} (hT : 2 ≤ T) {b : ℕ → ℝ}
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ T - 1) :
    tailMass T b i * tailMass T b (T - i) = excess T b i := by
  have hconst := normProfile_ratio_const hT hG hGb hi1 hi2
  have hGi : 0 < excess T b i := hG i hi1 hi2
  have hG1 : 0 < excess T b 1 := hG 1 (by omega) (by omega)
  have hh1 : 0 < normProfile T b 1 := normProfile_pos hG hGb (by omega) (by omega)
  have hsq : (scaleFactor T b) ^ 2 = excess T b 1 / normProfile T b 1 := scaleFactor_sq hT hG hGb
  unfold tailMass
  have hmul : scaleFactor T b * normProfile T b i * (scaleFactor T b * normProfile T b (T - i)) =
      (scaleFactor T b) ^ 2 * (normProfile T b i * normProfile T b (T - i)) := by ring
  rw [hmul, hsq]
  have hnum : normProfile T b i * normProfile T b (T - i) =
      normProfile T b 1 / excess T b 1 * excess T b i := by
    exact (div_eq_iff hGi.ne').mp hconst
  rw [hnum]
  field_simp [hh1.ne', hG1.ne']
  ring

lemma letterMass_nonneg {T : ℕ} (hT : 2 ≤ T) {b : ℕ → ℝ}
    (hb : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 ≤ b i)
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i)
    (i : ℕ) :
    0 ≤ letterMass T b i := by
  unfold letterMass
  split_ifs with h
  · exact div_nonneg (hb i h.1 h.2) (tailMass_pos hT hG hGb h.1 h.2).le
  · exact le_refl 0

/-- Scaling identity: `a i * H i = b i`. -/
theorem letterMass_mul_tailMass {T : ℕ} (hT : 2 ≤ T) {b : ℕ → ℝ}
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ T - 1) :
    letterMass T b i * tailMass T b i = b i := by
  unfold letterMass
  rw [if_pos ⟨hi1, hi2⟩]
  exact div_mul_cancel₀ _ (tailMass_pos hT hG hGb hi1 hi2).ne'

/-- Increment identity: `H i - H (i - 1) = a (T - i)` for all `1 ≤ i ≤ T - 1` (including `i = 1`). -/
theorem tailMass_increment {T : ℕ} (hT : 2 ≤ T) {b : ℕ → ℝ}
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ T - 1) :
    tailMass T b i - tailMass T b (i - 1) = letterMass T b (T - i) := by
  have hHti : 0 < tailMass T b (T - i) := tailMass_pos hT hG hGb (by omega) (by omega)
  have ha : letterMass T b (T - i) = b (T - i) / tailMass T b (T - i) := by
    unfold letterMass
    rw [if_pos ⟨by omega, by omega⟩]
  rw [ha]
  by_cases h1 : i = 1
  · subst h1
    rw [show (1 : ℕ) - 1 = 0 by omega, tailMass_zero, sub_zero]
    have hprod := tailMass_mul_symm hT hG hGb (i := 1) (by omega) (by omega)
    rw [excess_one hT] at hprod
    exact eq_div_of_mul_eq hHti.ne' hprod
  · have hi2' : 2 ≤ i := by omega
    have hrec := normProfile_rec b hi2' hi2
    have hGi : 0 < excess T b i := hG i hi1 hi2
    have hHi : 0 < tailMass T b i := tailMass_pos hT hG hGb hi1 hi2
    have hprod := tailMass_mul_symm hT hG hGb hi1 hi2
    have hsub : tailMass T b i - tailMass T b (i - 1) =
        tailMass T b i * (b (T - i) / excess T b i) := by
      unfold tailMass
      rw [hrec]
      ring
    rw [hsub, ← hprod]
    field_simp [hHi.ne', hHti.ne']
    ring

/-- Tail-sum identity: `H i = ∑_{j=T-i}^{T-1} a j`. -/
theorem tailMass_eq_sum_tail {T : ℕ} (hT : 2 ≤ T) {b : ℕ → ℝ}
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ T - 1) :
    tailMass T b i = ∑ j ∈ Icc (T - i) (T - 1), letterMass T b j := by
  -- First show `H i = ∑ k ∈ Icc 1 i, a (T - k)` by induction on `i`
  have htelescope : ∀ m, m ≤ T - 1 →
      tailMass T b m = ∑ k ∈ Icc 1 m, letterMass T b (T - k) := by
    intro m hm
    induction m with
    | zero =>
      simp [tailMass_zero]
    | succ k ih =>
      have hk : k ≤ T - 1 := by omega
      have hset : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnm : k + 1 ∉ Icc 1 k := by
        simp only [mem_Icc]; omega
      rw [hset, sum_insert hnm, ← ih hk]
      have hinc := tailMass_increment hT hG hGb (i := k + 1) (by omega) hm
      simp only [add_tsub_cancel_right] at hinc
      linarith
  rw [htelescope i hi2]
  -- Reindex `k ↦ T - k` from `Icc 1 i` to `Icc (T - i) (T - 1)`
  refine Finset.sum_nbij (fun k => T - k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_Icc] at hk ⊢
    omega
  · intro k₁ hk₁ k₂ hk₂ hEq
    simp only [Finset.mem_coe, mem_Icc] at hk₁ hk₂
    dsimp only at hEq
    omega
  · intro j hj
    simp only [Finset.mem_coe, mem_Icc] at hj
    exact ⟨T - j, by simp only [Finset.mem_coe, mem_Icc]; omega, by dsimp only; omega⟩
  · intro k _
    rfl

/-- Threshold-graph form of `H i`: `H i = ∑_{j=1}^{T-1} 1_{i+j ≥ T} a j`. -/
theorem tailMass_eq_threshold_sum {T : ℕ} (hT : 2 ≤ T) {b : ℕ → ℝ}
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ T - 1) :
    tailMass T b i = ∑ j ∈ Icc 1 (T - 1), if T ≤ i + j then letterMass T b j else 0 := by
  rw [tailMass_eq_sum_tail hT hG hGb hi1 hi2, ← sum_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_Icc]
  omega

/-- Total mass of `a`: `A = H (T - 1) = ∑_{j=1}^{T-1} a j`. -/
theorem scaleFactor_eq_sum {T : ℕ} (hT : 2 ≤ T) {b : ℕ → ℝ}
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i) :
    scaleFactor T b = ∑ j ∈ Icc 1 (T - 1), letterMass T b j := by
  rw [← tailMass_top hT, tailMass_eq_sum_tail hT hG hGb (by omega) (le_refl _)]
  have h1 : T - (T - 1) = 1 := by omega
  rw [h1]

/-- Symmetric scaling equation on the threshold graph: `a i * ∑_{j : i+j ≥ T} a j = b i`. -/
theorem symmetric_scaling_threshold_eq {T : ℕ} (hT : 2 ≤ T) {b : ℕ → ℝ}
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ T - 1) :
    letterMass T b i * (∑ j ∈ Icc 1 (T - 1), if T ≤ i + j then letterMass T b j else 0) = b i := by
  rw [← tailMass_eq_threshold_sum hT hG hGb hi1 hi2]
  exact letterMass_mul_tailMass hT hG hGb hi1 hi2

/-- Lower bound from Section 2: `h i ≥ G i / A^2`. -/
theorem normProfile_ge_excess_div_A_sq {T : ℕ} (hT : 2 ≤ T) {b : ℕ → ℝ}
    (hb : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 ≤ b i)
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ T - 1) :
    excess T b i / (scaleFactor T b) ^ 2 ≤ normProfile T b i := by
  have hA : 0 < scaleFactor T b := scaleFactor_pos hT hG hGb
  have hA2 : 0 < (scaleFactor T b) ^ 2 := sq_pos_of_pos hA
  have hprod : (scaleFactor T b) ^ 2 * (normProfile T b i * normProfile T b (T - i)) =
      excess T b i := by
    have := tailMass_mul_symm hT hG hGb hi1 hi2
    unfold tailMass at this
    linarith
  have hhi : 0 < normProfile T b i := normProfile_pos hG hGb hi1 hi2
  have hhti_le : normProfile T b (T - i) ≤ 1 := normProfile_le_one hb hG hGb (by omega) (by omega)
  rw [div_le_iff₀ hA2]
  have hle : normProfile T b i * normProfile T b (T - i) ≤ normProfile T b i :=
    mul_le_of_le_one_right hhi.le hhti_le
  nlinarith

/-- Rescaled letter mass identity from Section 2: `A * a i = b i / h i`. -/
theorem scaleFactor_mul_letterMass {T : ℕ} (hT : 2 ≤ T) {b : ℕ → ℝ}
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ T - 1) :
    scaleFactor T b * letterMass T b i = b i / normProfile T b i := by
  unfold letterMass tailMass
  rw [if_pos ⟨hi1, hi2⟩]
  have hA : scaleFactor T b ≠ 0 := (scaleFactor_pos hT hG hGb).ne'
  have hh : normProfile T b i ≠ 0 := (normProfile_pos hG hGb hi1 hi2).ne'
  field_simp [hA, hh]
  ring

/-- Normalized letter mass difference: `a i / A = h (T - i) - h (T - i - 1)`. -/
theorem letterMass_div_scaleFactor {T : ℕ} (hT : 2 ≤ T) {b : ℕ → ℝ}
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ T - 1) :
    letterMass T b i / scaleFactor T b =
      normProfile T b (T - i) - normProfile T b (T - i - 1) := by
  have hinc := tailMass_increment hT hG hGb (i := T - i) (by omega) (by omega)
  have hsub : T - (T - i) = i := by omega
  rw [hsub] at hinc
  have hA : scaleFactor T b ≠ 0 := (scaleFactor_pos hT hG hGb).ne'
  rw [← hinc]
  unfold tailMass
  field_simp [hA]
  ring

end ScalingConstruction

/-! ### Structure, Existence, Uniqueness, and Necessary-and-Sufficient Characterization -/

section ExistenceUniqueness

/-- A finite symmetric scaling solution for threshold `T` and inventory `b`. -/
structure SymmetricScaling (T : ℕ) (b : ℕ → ℝ) where
  a : ℕ → ℝ
  H : ℕ → ℝ
  A : ℝ
  a_nonneg : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 ≤ a i
  H_pos : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < H i
  H_eq_sum : ∀ i, 1 ≤ i → i ≤ T - 1 → H i = ∑ j ∈ Icc (T - i) (T - 1), a j
  A_eq : A = H (T - 1)
  a_mul_H : ∀ i, 1 ≤ i → i ≤ T - 1 → a i * H i = b i
  H_mul_symm : ∀ i, 1 ≤ i → i ≤ T - 1 → H i * H (T - i) = excess T b i
  H_div_A_eq_prod :
    ∀ i, 1 ≤ i → i ≤ T - 1 → H i / A = ∏ j ∈ Icc 1 (T - i - 1), (1 - b j / excess T b j)

/-- Explicit construction of a `SymmetricScaling` witness. -/
noncomputable def mkSymmetricScaling {T : ℕ} (hT : 2 ≤ T) {b : ℕ → ℝ}
    (hb : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 ≤ b i)
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i) :
    SymmetricScaling T b where
  a := letterMass T b
  H := tailMass T b
  A := scaleFactor T b
  a_nonneg := fun i _ _ => letterMass_nonneg hT hb hG hGb i
  H_pos := fun _ hi1 hi2 => tailMass_pos hT hG hGb hi1 hi2
  H_eq_sum := fun _ hi1 hi2 => tailMass_eq_sum_tail hT hG hGb hi1 hi2
  A_eq := (tailMass_top hT b).symm
  a_mul_H := fun _ hi1 hi2 => letterMass_mul_tailMass hT hG hGb hi1 hi2
  H_mul_symm := fun _ hi1 hi2 => tailMass_mul_symm hT hG hGb hi1 hi2
  H_div_A_eq_prod := fun i hi1 _ => by
    rw [tailMass_div_scaleFactor hT hG hGb i, normProfile_eq_prod T b hi1]

/-- Existence of a finite symmetric scaling under the Section 1 positivity conditions. -/
theorem exists_symmetric_scaling {T : ℕ} (hT : 2 ≤ T) {b : ℕ → ℝ}
    (hb : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 ≤ b i)
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i) :
    Nonempty (SymmetricScaling T b) :=
  ⟨mkSymmetricScaling hT hb hG hGb⟩

/-- Any solution to `a' i * (∑_{j=T-i}^{T-1} a' j) = b i` automatically satisfies
    `H' i * H' (T - i) = G i`! -/
theorem tail_mul_symm_of_scaling {T : ℕ} {b a' : ℕ → ℝ}
    (hEq : ∀ i, 1 ≤ i → i ≤ T - 1 →
      a' i * (∑ j ∈ Icc (T - i) (T - 1), a' j) = b i)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ T - 1) :
    (∑ j ∈ Icc (T - i) (T - 1), a' j) * (∑ k ∈ Icc i (T - 1), a' k) = excess T b i := by
  -- Express `excess T b i = (∑_{j=i}^{T-1} b j) - (∑_{k=1}^{T-i-1} b k)`
  have hex : excess T b i =
      (∑ j ∈ Icc i (T - 1), b j) - (∑ k ∈ Icc 1 (T - i - 1), b k) := by
    have htail : ∑ j ∈ Icc i (T - 1), b j = totalMass T b - prefixSum b (i - 1) := by
      have hle : i - 1 ≤ T - 1 := by omega
      have hadd : i - 1 + 1 = i := by omega
      have := prefixSum_eq_sum_sub b hle
      rw [hadd] at this
      exact this
    rw [htail]
    unfold excess prefixSum
    ring
  rw [hex]
  -- Rewrite `b j` as `a' j * ∑_{k=T-j}^{T-1} a' k` inside both sums
  have hS1 : ∑ j ∈ Icc i (T - 1), b j =
      ∑ j ∈ Icc i (T - 1), ∑ k ∈ Icc 1 (T - 1), if T ≤ j + k then a' j * a' k else 0 := by
    refine sum_congr rfl fun j hj => ?_
    simp only [mem_Icc] at hj
    rw [← hEq j (by omega) hj.2, mul_sum, ← sum_filter]
    congr 1
    ext k
    simp only [mem_filter, mem_Icc]
    omega
  have hS2 : ∑ k ∈ Icc 1 (T - i - 1), b k =
      ∑ j ∈ Icc i (T - 1), ∑ k ∈ Icc 1 (T - i - 1), if T ≤ j + k then a' j * a' k else 0 := by
    calc ∑ k ∈ Icc 1 (T - i - 1), b k
        = ∑ k ∈ Icc 1 (T - i - 1), ∑ j ∈ Icc i (T - 1), if T ≤ j + k then a' j * a' k else 0 := by
            refine sum_congr rfl fun k hk => ?_
            simp only [mem_Icc] at hk
            rw [← hEq k hk.1 (by omega), mul_sum, ← sum_filter]
            have hset : Icc (T - k) (T - 1) = (Icc i (T - 1)).filter (fun j => T ≤ j + k) := by
              ext j
              simp only [mem_filter, mem_Icc]
              omega
            rw [hset]
            refine sum_congr rfl fun j _ => mul_comm (a' k) (a' j)
      _ = ∑ j ∈ Icc i (T - 1), ∑ k ∈ Icc 1 (T - i - 1), if T ≤ j + k then a' j * a' k else 0 :=
            sum_comm
  rw [hS1, hS2, ← sum_sub_distrib]
  -- For each `j ∈ [i, T-1]`, subtracting `k ∈ [1, T-i-1]` from `k ∈ [1, T-1]` leaves `k ∈ [T-i, T-1]`
  have hinner : ∀ j ∈ Icc i (T - 1),
      (∑ k ∈ Icc 1 (T - 1), if T ≤ j + k then a' j * a' k else 0) -
        (∑ k ∈ Icc 1 (T - i - 1), if T ≤ j + k then a' j * a' k else 0) =
      ∑ k ∈ Icc (T - i) (T - 1), a' j * a' k := by
    intro j hj
    simp only [mem_Icc] at hj
    have hdisj : Disjoint (Icc 1 (T - i - 1)) (Icc (T - i) (T - 1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [mem_Icc] at hk1 hk2
      omega
    have hunion : Icc 1 (T - i - 1) ∪ Icc (T - i) (T - 1) = Icc 1 (T - 1) := by
      ext k
      simp only [mem_union, mem_Icc]
      omega
    rw [← hunion, sum_union hdisj, add_sub_cancel_left]
    refine sum_congr rfl fun k hk => ?_
    simp only [mem_Icc] at hk
    rw [if_pos (by omega)]
  rw [sum_congr rfl hinner]
  calc (∑ j ∈ Icc (T - i) (T - 1), a' j) * (∑ k ∈ Icc i (T - 1), a' k)
      = (∑ k ∈ Icc i (T - 1), a' k) * (∑ j ∈ Icc (T - i) (T - 1), a' j) := mul_comm _ _
    _ = ∑ k ∈ Icc i (T - 1), ∑ j ∈ Icc (T - i) (T - 1), a' k * a' j := by
        rw [sum_mul]
        refine sum_congr rfl fun k _ => mul_sum _ _ _

/-- Uniqueness of positive-tail symmetric scaling on `{1, ..., T - 1}`. -/
theorem unique_symmetric_scaling {T : ℕ} (hT : 2 ≤ T) {b a' : ℕ → ℝ}
    (hH_pos : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < ∑ j ∈ Icc (T - i) (T - 1), a' j)
    (hEq : ∀ i, 1 ≤ i → i ≤ T - 1 →
      a' i * (∑ j ∈ Icc (T - i) (T - 1), a' j) = b i) :
    (∀ i, 1 ≤ i → i ≤ T - 1 →
      (∑ j ∈ Icc (T - i) (T - 1), a' j) = tailMass T b i) ∧
    (∀ i, 1 ≤ i → i ≤ T - 1 → a' i = letterMass T b i) := by
  let H' : ℕ → ℝ := fun i => if i = 0 then 0 else ∑ j ∈ Icc (T - i) (T - 1), a' j
  have hH'_eq : ∀ i, 1 ≤ i → H' i = ∑ j ∈ Icc (T - i) (T - 1), a' j := by
    intro i hi
    simp only [H', show i ≠ 0 by omega, ↓reduceIte]
  have hH'_pos : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < H' i := by
    intro i hi1 hi2
    rw [hH'_eq i hi1]
    exact hH_pos i hi1 hi2
  have hH'_prod : ∀ i, 1 ≤ i → i ≤ T - 1 → H' i * H' (T - i) = excess T b i := by
    intro i hi1 hi2
    rw [hH'_eq i hi1, hH'_eq (T - i) (by omega), show T - (T - i) = i by omega]
    exact tail_mul_symm_of_scaling hEq hi1 hi2
  have hG_pos : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i := by
    intro i hi1 hi2
    rw [← hH'_prod i hi1 hi2]
    exact mul_pos (hH'_pos i hi1 hi2) (hH'_pos (T - i) (by omega) (by omega))
  -- Increment `H' i - H' (i - 1) = a' (T - i)` for `2 ≤ i ≤ T - 1`
  have hH'_inc : ∀ i, 2 ≤ i → i ≤ T - 1 → H' i - H' (i - 1) = a' (T - i) := by
    intro i hi1 hi2
    rw [hH'_eq i (by omega), hH'_eq (i - 1) (by omega)]
    have hset : Icc (T - i) (T - 1) = insert (T - i) (Icc (T - (i - 1)) (T - 1)) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    have hnm : T - i ∉ Icc (T - (i - 1)) (T - 1) := by
      simp only [mem_Icc]; omega
    rw [hset, sum_insert hnm]
    ring
  -- Recurrence `H' (i - 1) = H' i * (1 - b (T - i) / G i)` for `2 ≤ i ≤ T - 1`
  have hH'_rec : ∀ i, 2 ≤ i → i ≤ T - 1 →
      H' (i - 1) = H' i * (1 - b (T - i) / excess T b i) := by
    intro i hi1 hi2
    have hinc := hH'_inc i hi1 hi2
    have ha_eq : a' (T - i) * H' (T - i) = b (T - i) := by
      rw [hH'_eq (T - i) (by omega)]
      exact hEq (T - i) (by omega) (by omega)
    have hHi : H' i ≠ 0 := (hH'_pos i (by omega) hi2).ne'
    have hHti : H' (T - i) ≠ 0 := (hH'_pos (T - i) (by omega) (by omega)).ne'
    have hprod := hH'_prod i (by omega) hi2
    rw [← hprod, ← ha_eq]
    have : H' (i - 1) = H' i - a' (T - i) := by linarith
    rw [this]
    field_simp [hHi, hHti]
    ring
  -- By downward induction, `H' i = H' (T - 1) * normProfile T b i` for `1 ≤ i ≤ T - 1`
  have hH'_scale : ∀ k, k ≤ T - 2 →
      H' (T - 1 - k) = H' (T - 1) * normProfile T b (T - 1 - k) := by
    intro k hk
    induction k with
    | zero =>
      simp [normProfile_top hT]
    | succ m ih =>
      have hm : m ≤ T - 2 := by omega
      have hsub : T - 1 - (m + 1) = (T - 1 - m) - 1 := by omega
      rw [hsub]
      rw [hH'_rec (T - 1 - m) (by omega) (by omega)]
      rw [ih hm, normProfile_rec b (i := T - 1 - m) (by omega) (by omega)]
      ring
  have hH'_prop : ∀ i, 1 ≤ i → i ≤ T - 1 → H' i = H' (T - 1) * normProfile T b i := by
    intro i hi1 hi2
    have h := hH'_scale (T - 1 - i) (by omega)
    have hsub : T - 1 - (T - 1 - i) = i := by omega
    rw [hsub] at h
    exact h
  -- Determine `H' (T - 1) = scaleFactor T b` from `H' 1 * H' (T - 1) = G 1`
  have hA'_eq : H' (T - 1) = scaleFactor T b := by
    have h1 := hH'_prod 1 (by omega) (by omega)
    have hH1 := hH'_prop 1 (by omega) (by omega)
    have hA'_pos : 0 < H' (T - 1) := hH'_pos (T - 1) (by omega) (le_refl _)
    have hh1_pos : 0 < normProfile T b 1 := by
      have hH1_pos : 0 < H' 1 := hH'_pos 1 (by omega) (by omega)
      rw [hH1] at hH1_pos
      exact pos_of_mul_pos_right hH1_pos hA'_pos.le
    have hsq : (H' (T - 1)) ^ 2 = excess T b 1 / normProfile T b 1 := by
      rw [hH1] at h1
      have : (H' (T - 1)) ^ 2 * normProfile T b 1 = excess T b 1 := by linarith
      exact eq_div_of_mul_eq hh1_pos.ne' this
    unfold scaleFactor
    rw [← hsq, Real.sqrt_sq hA'_pos.le]
  have hH_all : ∀ i, 1 ≤ i → i ≤ T - 1 →
      (∑ j ∈ Icc (T - i) (T - 1), a' j) = tailMass T b i := by
    intro i hi1 hi2
    rw [← hH'_eq i hi1, hH'_prop i hi1 hi2, hA'_eq]
    rfl
  refine ⟨hH_all, fun i hi1 hi2 => ?_⟩
  have hH_eq := hH_all i hi1 hi2
  have hH_pos_i : 0 < tailMass T b i := by
    rw [← hH_eq]
    exact hH_pos i hi1 hi2
  have h1 := hEq i hi1 hi2
  rw [hH_eq] at h1
  unfold letterMass
  rw [if_pos ⟨hi1, hi2⟩]
  exact eq_div_of_mul_eq hH_pos_i.ne' h1

/-- Complete necessary-and-sufficient characterization of positive-tail symmetric scalings. -/
theorem exists_symmetric_scaling_iff {T : ℕ} (hT : 2 ≤ T) (b : ℕ → ℝ) :
    (∃ a : ℕ → ℝ,
      (∀ i, 1 ≤ i → i ≤ T - 1 → 0 ≤ a i) ∧
      (∀ i, 1 ≤ i → i ≤ T - 1 → 0 < ∑ j ∈ Icc (T - i) (T - 1), a j) ∧
      (∀ i, 1 ≤ i → i ≤ T - 1 → a i * (∑ j ∈ Icc (T - i) (T - 1), a j) = b i)) ↔
    (∀ i, 1 ≤ i → i ≤ T - 1 → 0 ≤ b i) ∧
    (∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i) ∧
    (∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i) := by
  constructor
  · rintro ⟨a, ha, hH_pos, hEq⟩
    have hprod : ∀ i, 1 ≤ i → i ≤ T - 1 →
        (∑ j ∈ Icc (T - i) (T - 1), a j) * (∑ k ∈ Icc i (T - 1), a k) = excess T b i :=
      fun i hi1 hi2 => tail_mul_symm_of_scaling hEq hi1 hi2
    refine ⟨?_, ?_, ?_⟩
    · intro i hi1 hi2
      rw [← hEq i hi1 hi2]
      exact mul_nonneg (ha i hi1 hi2) (hH_pos i hi1 hi2).le
    · intro i hi1 hi2
      rw [← hprod i hi1 hi2]
      have h1 := hH_pos i hi1 hi2
      have h2 := hH_pos (T - i) (by omega) (by omega)
      rw [show T - (T - i) = i by omega] at h2
      exact mul_pos h1 h2
    · intro i hi1 hi2
      have hHi := hH_pos i hi1 (by omega)
      have hH_prev := hH_pos (T - i - 1) (by omega) (by omega)
      have hset : Icc i (T - 1) = insert i (Icc (i + 1) (T - 1)) := by
        ext j; simp only [mem_Icc, mem_insert]; omega
      have hnm : i ∉ Icc (i + 1) (T - 1) := by
        simp only [mem_Icc]; omega
      have hsub_idx : T - (T - i - 1) = i + 1 := by omega
      rw [hsub_idx] at hH_prev
      have hG_sub : excess T b i - b i =
          (∑ j ∈ Icc (T - i) (T - 1), a j) * (∑ k ∈ Icc (i + 1) (T - 1), a k) := by
        rw [← hprod i hi1 (by omega), ← hEq i hi1 (by omega), hset, sum_insert hnm]
        ring
      have hpos : 0 < excess T b i - b i := by
        rw [hG_sub]
        exact mul_pos hHi hH_prev
      linarith
  · rintro ⟨hb, hG, hGb⟩
    refine ⟨letterMass T b, fun i _ _ => letterMass_nonneg hT hb hG hGb i, ?_, ?_⟩
    · intro i hi1 hi2
      rw [← tailMass_eq_sum_tail hT hG hGb hi1 hi2]
      exact tailMass_pos hT hG hGb hi1 hi2
    · intro i hi1 hi2
      rw [← tailMass_eq_sum_tail hT hG hGb hi1 hi2]
      exact letterMass_mul_tailMass hT hG hGb hi1 hi2

end ExistenceUniqueness

/-! ### Threshold-graph matrix, Markov transition kernel, and Section 3–4 identities -/

section ThresholdMatrixAndMarkov

/-- Symmetric threshold-graph weight matrix `W i j = 1_{i+j ≥ T} a i a j`. -/
noncomputable def weightMatrix (T : ℕ) (b : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if T ≤ i + j then letterMass T b i * letterMass T b j else 0

/-- Markov transition kernel `P i j = 1_{i+j ≥ T} a j / H i` from Section 3. -/
noncomputable def transitionKernel (T : ℕ) (b : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if T ≤ i + j then letterMass T b j / tailMass T b i else 0

lemma weightMatrix_symm (T : ℕ) (b : ℕ → ℝ) (i j : ℕ) :
    weightMatrix T b i j = weightMatrix T b j i := by
  unfold weightMatrix
  rw [add_comm, mul_comm]

lemma weightMatrix_nonneg {T : ℕ} (hT : 2 ≤ T) {b : ℕ → ℝ}
    (hb : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 ≤ b i)
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i)
    (i j : ℕ) :
    0 ≤ weightMatrix T b i j := by
  unfold weightMatrix
  split_ifs
  · exact mul_nonneg (letterMass_nonneg hT hb hG hGb i) (letterMass_nonneg hT hb hG hGb j)
  · exact le_refl 0

theorem weightMatrix_row_sum {T : ℕ} (hT : 2 ≤ T) {b : ℕ → ℝ}
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ T - 1) :
    ∑ j ∈ Icc 1 (T - 1), weightMatrix T b i j = b i := by
  have hrewrite :
      ∑ j ∈ Icc 1 (T - 1), weightMatrix T b i j =
        letterMass T b i * ∑ j ∈ Icc 1 (T - 1), if T ≤ i + j then letterMass T b j else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold weightMatrix
    split_ifs <;> ring
  rw [hrewrite]
  exact symmetric_scaling_threshold_eq hT hG hGb hi1 hi2

theorem transitionKernel_nonneg {T : ℕ} (hT : 2 ≤ T) {b : ℕ → ℝ}
    (hb : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 ≤ b i)
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ T - 1) (j : ℕ) :
    0 ≤ transitionKernel T b i j := by
  unfold transitionKernel
  split_ifs
  · exact div_nonneg (letterMass_nonneg hT hb hG hGb j) (tailMass_pos hT hG hGb hi1 hi2).le
  · exact le_refl 0

theorem transitionKernel_row_sum {T : ℕ} (hT : 2 ≤ T) {b : ℕ → ℝ}
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ T - 1) :
    ∑ j ∈ Icc 1 (T - 1), transitionKernel T b i j = 1 := by
  have hHi : tailMass T b i ≠ 0 := (tailMass_pos hT hG hGb hi1 hi2).ne'
  have hrewrite :
      ∑ j ∈ Icc 1 (T - 1), transitionKernel T b i j =
        (∑ j ∈ Icc 1 (T - 1), if T ≤ i + j then letterMass T b j else 0) / tailMass T b i := by
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    unfold transitionKernel
    split_ifs <;> simp
  rw [hrewrite, ← tailMass_eq_threshold_sum hT hG hGb hi1 hi2, div_self hHi]

/-- Detailed balance (Section 3): `b i * P i j = b j * P j i`. -/
theorem transitionKernel_detailed_balance {T : ℕ} (hT : 2 ≤ T) {b : ℕ → ℝ}
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i)
    {i j : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ T - 1) (hj1 : 1 ≤ j) (hj2 : j ≤ T - 1) :
    b i * transitionKernel T b i j = b j * transitionKernel T b j i := by
  unfold transitionKernel
  have hcomm : T ≤ i + j ↔ T ≤ j + i := by rw [add_comm]
  by_cases h : T ≤ i + j
  · rw [if_pos h, if_pos (hcomm.mp h)]
    have hbi : b i = letterMass T b i * tailMass T b i :=
      (letterMass_mul_tailMass hT hG hGb hi1 hi2).symm
    have hbj : b j = letterMass T b j * tailMass T b j :=
      (letterMass_mul_tailMass hT hG hGb hj1 hj2).symm
    have hHi : tailMass T b i ≠ 0 := (tailMass_pos hT hG hGb hi1 hi2).ne'
    have hHj : tailMass T b j ≠ 0 := (tailMass_pos hT hG hGb hj1 hj2).ne'
    rw [hbi, hbj]
    field_simp [hHi, hHj]
    ring
  · rw [if_neg h, if_neg (mt hcomm.mpr h)]
    ring

/-- Sum identity used in Section 4: `∑_{i=1}^{T-1} b i / H i = A`. -/
theorem sum_inventory_div_tailMass {T : ℕ} (hT : 2 ≤ T) {b : ℕ → ℝ}
    (hG : ∀ i, 1 ≤ i → i ≤ T - 1 → 0 < excess T b i)
    (hGb : ∀ i, 1 ≤ i → i < T - 1 → b i < excess T b i) :
    ∑ i ∈ Icc 1 (T - 1), b i / tailMass T b i = scaleFactor T b := by
  rw [scaleFactor_eq_sum hT hG hGb]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_Icc] at hi
  unfold letterMass
  rw [if_pos hi]

end ThresholdMatrixAndMarkov

end RulerScaling

#print axioms RulerScaling.tailMass_mul_symm
#print axioms RulerScaling.letterMass_mul_tailMass
#print axioms RulerScaling.tailMass_eq_sum_tail
#print axioms RulerScaling.symmetric_scaling_threshold_eq
#print axioms RulerScaling.exists_symmetric_scaling
#print axioms RulerScaling.unique_symmetric_scaling
#print axioms RulerScaling.exists_symmetric_scaling_iff
#print axioms RulerScaling.weightMatrix_row_sum
#print axioms RulerScaling.transitionKernel_row_sum
#print axioms RulerScaling.transitionKernel_detailed_balance
#print axioms RulerScaling.sum_inventory_div_tailMass
