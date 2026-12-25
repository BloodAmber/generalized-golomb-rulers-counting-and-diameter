import Diameter.Linear.PolynomialLong

noncomputable section
open Classical TourFiber Greedy Real
namespace LMGraph

lemma factorial_power (K : ℝ) (hk : 0 < K) (n r : ℕ)
    (hn : exp ((r:ℝ)+1) ≤ n) (hl : log K ≤ n) :
    K ^ r ≤ (n.factorial : ℝ) := by
  have h := (div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))).mp
    (Real.pow_div_factorial_le_exp (x := (n : ℝ)) (by positivity) n)
  apply le_of_mul_le_mul_left _ (exp_pos (n : ℝ))
  calc
    _ = exp ((n:ℝ) + r * log K) := by rw [exp_add,exp_nat_mul,exp_log hk]
    _ ≤ exp ((n:ℝ) * (r+1:ℝ)) :=
      exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg r : (0:ℝ) ≤ r)])
    _ = exp ((r:ℝ)+1) ^ n := exp_nat_mul _ _
    _ ≤ _ := (pow_le_pow_left₀ (exp_pos _).le hn n).trans h

lemma drift_power (K L M V D : ℝ) (r : ℕ) (hk : 4 ≤ K) (hl : 30 ≤ L)
    (hr : (r:ℝ) ≤ L) (hm : 0 ≤ M) (hm' : M ≤ L + 1)
    (hv : 0 ≤ V) (hv' : V ≤ K + 1) (hd : 20 * K * L ^ 2 ≤ D) :
    -D + (1 + (exp 1 - 1) * (2 * M * (V * (1 + L)))) ≤ -(r:ℝ)*L := by
  have hd' : 20*K*L^2 ≤ 3/2*(D-r*L) := by
    linarith [mul_le_mul_of_nonneg_right hr (by linarith : 0 ≤ L),
      mul_le_mul_of_nonneg_right hk (sq_nonneg L),sq_nonneg L]
  have h := drift K L (3/2*M) V (3/2*(D-r*L)) hk hl
    (by positivity) (by linarith) hv hv' hd'
  linarith

variable {K t : ℕ} (hK : 4 ≤ K) (ht : t ≤ K) (b U m : ℕ) [NeZero m]

local notation "N" => Rectangles.network (graph (weaker hK) t b U) m

include ht in
theorem arbitrary_long (hm : m = K*(K+1)/2+t) (D r : ℕ) (hr : exp ((r:ℝ)+3) ≤ log K)
    (hl : 30 ≤ log K) (hd : 20 * K * (log K)^2 ≤ (D : ℝ)) :
    (Nat.card {s : (N).Experiment // ∃ d ≥ D, ∃ x, (N).Reads x s ∧
      d-1 ≤ (segSums (Network.readGaps weight x)).count d} : ℝ) /
      Nat.card (N).Experiment ≤ 6 / (K : ℝ)^r := by
  have hk : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hk0 : (0 : ℝ) < K := by linarith
  let M := ⌈log K⌉₊
  have hM : log K ≤ (M : ℝ) := Nat.le_ceil _
  have hM' : (M : ℝ) ≤ log K + 1 := (Nat.ceil_lt_add_one (by linarith)).le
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
  have hf := factorial_power K hk0 (M+1) (r+2) (by push_cast; rw [show (r:ℝ)+2+1 = r+3 by ring]; linarith) (by push_cast; linarith)
  have h1 : (Fintype.card (Vertex K t) : ℝ)^2 / (M+1).factorial ≤ 4 / (K : ℝ)^r := by
    refine (div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity)
      (show (Fintype.card (Vertex K t) : ℝ) ≤ 2 * K by linarith) 2)
      (by positivity) hf).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact le_of_eq (by rw [pow_add]; ring)
  have hrl : (r:ℝ) ≤ log K := by linarith [add_one_le_exp ((r:ℝ)+3)]
  have h2 := drift_power K (log K) M (Fintype.card (Vertex K t)) D r hk hl hrl
    (by positivity) hM' (by positivity) hv hd
  have he : exp (-(r:ℝ) * log K) = 1 / (K : ℝ)^r := by
    rw [neg_mul, exp_neg, one_div]
    rw [exp_nat_mul, exp_log hk0]
  push_cast
  have h3 := exp_le_exp.mpr h2
  rw [he] at h3
  simp only [div_eq_mul_inv] at h1 h3 ⊢
  linarith

#print axioms arbitrary_long
open Filter in
theorem long_negligible {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ (hK : 4 ≤ K) (t : ℕ) (_ : t ≤ K) (b U m : ℕ) [NeZero m],
    m = K*(K+1)/2+t → ∀ D : ℕ, 20 * K * (log K)^2 ≤ (D : ℝ) →
    let net := Rectangles.network (graph (weaker hK) t b U) m
    (m:ℝ) * ((Nat.card {s : net.Experiment // ∃ d ≥ D, ∃ x, net.Reads x s ∧
      d-1 ≤ (segSums (Network.readGaps weight x)).count d} : ℝ) /
      Nat.card net.Experiment) < ε := by
  have hl : Tendsto (fun K : ℕ => log (K:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop (exp 6)),
    hl.eventually (eventually_ge_atTop 30), tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (12/ε))] with K h6 h30 he hK t ht b U m inst hm D hd
  have hk : (0:ℝ) < K := by positivity
  have hm' : (m:ℝ) ≤ 2*(K:ℝ)^2 := by
    have h : m ≤ 2*K^2 := by
      have : K*(K+1)/2 ≤ K*(K+1) := Nat.div_le_self _ _
      nlinarith
    exact_mod_cast h
  have ha := arbitrary_long hK ht b U m hm D 3 (by norm_num; exact h6) h30 hd
  refine lt_of_le_of_lt (mul_le_mul hm' ha (by positivity) (by positivity)) ?_
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  have h : 12 < (K:ℝ)*ε := (div_lt_iff₀ hε).mp he
  linarith [mul_lt_mul_of_pos_right h (show 0 < (K:ℝ)^2 by positivity)]

#print axioms long_negligible
end LMGraph
