import Diameter.Linear.AveragedLong
import Mathlib.Data.Complex.ExponentialBounds

noncomputable section
open Classical TourFiber Greedy Real
namespace LMGraph

lemma factorial_lower (K : ℝ) (hk : 0 < K) (n : ℕ)
    (hn : 60 ≤ (n : ℝ)) (hl : 2 * log K ≤ n) :
    K ^ 6 ≤ (n.factorial : ℝ) := by
  have h4 : exp 4 ≤ (n : ℝ) := by
    have h : exp 4 = exp 1 ^ 4 := by
      simp
    rw [h]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 4).trans (by norm_num; linarith)
  have h := (div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))).mp
    (Real.pow_div_factorial_le_exp (x := (n : ℝ)) (by positivity) n)
  apply le_of_mul_le_mul_left _ (exp_pos (n : ℝ))
  calc
    _ = exp ((n : ℝ) + 6 * log K) := by
      rw [exp_add, show exp (6 * log K) = K^6 by
        simpa [exp_log hk] using exp_nat_mul (log K) 6]
    _ ≤ exp ((n : ℝ) * 4) := exp_le_exp.mpr (by linarith)
    _ = exp 4 ^ n := exp_nat_mul _ _
    _ ≤ _ := (pow_le_pow_left₀ (exp_pos _).le h4 n).trans h

lemma drift (K L M V D : ℝ) (hk : 4 ≤ K) (hl : 30 ≤ L)
    (hm : 0 ≤ M) (hm' : M ≤ 2 * L + 1) (hv : 0 ≤ V) (hv' : V ≤ K + 1)
    (hd : 20 * K * L ^ 2 ≤ D) :
    -D + (1 + (exp 1 - 1) * (2 * M * (V * (1 + L)))) ≤ -4 * L := by
  have h0 : 0 ≤ 1 + L := by linarith
  have h : (exp 1 - 1) * (2 * M * (V * (1 + L))) ≤
      2 * (2 * (9/4 * L) * (5/4 * K * (5/4 * L))) := by
    refine mul_le_mul (by linarith [exp_one_lt_d9]) ?_ (by positivity) (by norm_num)
    have hk0 : 0 ≤ K := by linarith
    have hl0 : 0 ≤ L := by linarith
    exact mul_le_mul (by linarith) (mul_le_mul (by linarith) (by linarith) h0
      (by positivity)) (by positivity) (by positivity)
  have hl1 : L ≤ L ^ 2 := by nlinarith
  have hl2 := mul_le_mul_of_nonneg_right hk (sq_nonneg L)
  linarith

#print axioms factorial_lower
#print axioms drift

variable {K t : ℕ} (hK : 4 ≤ K) (ht : t ≤ K) (b U m : ℕ) [NeZero m]
lemma weaker (h : 4 ≤ K) : 2 ≤ K := by omega
local notation "N" => Rectangles.network (graph (weaker hK) t b U) m

include ht in
theorem polynomial_long (hm : m = K*(K+1)/2+t) (D : ℕ)
    (hl : 30 ≤ log K) (hd : 20 * K * (log K)^2 ≤ (D : ℝ)) :
    (Nat.card {s : (N).Experiment // ∃ d ≥ D, ∃ x, (N).Reads x s ∧
      d-1 ≤ (segSums (Network.readGaps weight x)).count d} : ℝ) /
      Nat.card (N).Experiment ≤ 6 / (K : ℝ)^4 := by
  have hk : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hk0 : (0 : ℝ) < K := by linarith
  let M := ⌈2 * log K⌉₊
  have hM : 2 * log K ≤ (M : ℝ) := Nat.le_ceil _
  have hM' : (M : ℝ) ≤ 2 * log K + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hD : K+1 < D := by
    have h1 : (1 : ℝ) ≤ log K ^ 2 := by nlinarith
    have : (K : ℝ) + 1 < D := by nlinarith [mul_le_mul_of_nonneg_left h1 hk0.le]
    exact_mod_cast this
  refine (averaged_long (by omega) ht b U m hm M D hD).trans ?_
  have hv : (Fintype.card (Vertex K t) : ℝ) ≤ (K : ℝ) + 1 := by
    suffices Fintype.card (Vertex K t) ≤ K+1 by exact_mod_cast this
    unfold Vertex
    rw [Fintype.card_fin]
    split <;> omega
  have hf := factorial_lower K hk0 (M+1) (by push_cast; linarith) (by push_cast; linarith)
  have h1 : (Fintype.card (Vertex K t) : ℝ)^2 / (M+1).factorial ≤ 4 / (K : ℝ)^4 := by
    refine (div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity)
      (show (Fintype.card (Vertex K t) : ℝ) ≤ 2 * K by linarith) 2)
      (by positivity) hf).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact le_of_eq (by ring)
  have h2 := drift K (log K) M (Fintype.card (Vertex K t)) D hk hl
    (by positivity) hM' (by positivity) hv hd
  have he : exp (-4 * log K) = 1 / (K : ℝ)^4 := by
    rw [neg_mul, exp_neg, one_div]
    congr 1
    simpa [exp_log hk0] using exp_nat_mul (log K) 4
  push_cast
  have h3 := exp_le_exp.mpr h2
  rw [he] at h3
  simp only [div_eq_mul_inv] at h1 h3 ⊢
  linarith

#print axioms polynomial_long
end LMGraph
