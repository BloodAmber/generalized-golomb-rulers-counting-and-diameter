import Diameter.Superlinear.AllSizesReduction

noncomputable section
open Classical Greedy ExactRuler Filter Real Adjacency
namespace Superlinear

def strongRare (f : ℕ → ℕ) (p a : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ v, Usable f n v →
    ((failed f n v).map (WordMass.stationaryMass (n+1) (stock f n v))).sum ≤
      exp (-(a*(n:ℝ)^p))

lemma absorb_strong {p a : ℝ} (hp : 1 < p) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
    exp (4*(p+2)*n*log n) * exp (-(a*(n:ℝ)^p)) ≤
      exp (-((a/2)*(n:ℝ)^p)) := by
  have hp' : 0 < p-1 := by linarith
  have h := ((isLittleO_log_rpow_atTop hp').tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).const_mul (4*(p+2))
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (show 0 < a/2 by positivity)),
    eventually_ge_atTop 1] with n hn hn'
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  change 4*(p+2)*(log n / (n:ℝ)^(p-1)) < a/2 at hn
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), rpow_sub hn0, rpow_one] at hn
  have hu := mul_lt_mul_of_pos_right hn hn0
  rw [mul_assoc (a/2), div_mul_cancel₀ _ hn0.ne'] at hu
  have heq : 4*(p+2)*(n:ℝ)*log n = 4*(p+2)*log n * (n:ℝ) := by ring
  rw [← exp_add, exp_le_exp]
  linarith

lemma rare_of_strong {f : ℕ → ℕ} {p a : ℝ} (ha : 0 < a) (h : strongRare f p a) :
    rare f p a := by
  have hl : ∀ᶠ n : ℕ in atTop, (1:ℝ) ≤ log n :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [h, hl] with n hn hlog v hv
  refine (hn v hv).trans (exp_le_exp.mpr (neg_le_neg ?_))
  exact div_le_self (by positivity) hlog

theorem enumeration_of_strong {f : ℕ → ℕ} {p c a : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Growth f p c) (ha : 0 < a) (hr : strongRare f p a) :
    ∀ᶠ n in atTop,
      let W := candidates f n (f (n+1))
      let E := good f (n+1) 0
      0 < E.length ∧ (∀ g, g ∈ E ↔ Minimal f (cap f (n+1)) g) ∧
      W.length * invFact f (n+1) = adjProduct (n+2) (greedyList f (n+1) 0) ∧
      1 - (E.length:ℝ)/W.length ∈ Set.Icc 0 (exp (-((a/2)*(n:ℝ)^p))) := by
  filter_upwards [enumeration_of_rare hp hc hf ha (rare_of_strong ha hr),
    full_usable hp hc hf, hr,
    RulerScaling.uniform_peak hp hc hf (by norm_num : (0:ℝ)<1/2) (by norm_num),
    InventoryBridge.cost_bound hp (by positivity : 0 < (1+1/2)*c),
    absorb_strong hp ha, eventually_ge_atTop 1] with n he hv hsr hpk hcb hab hn1
  intro W E
  obtain ⟨hpos, hmin, hprod, hmem⟩ := he
  refine ⟨hpos, hmin, hprod, hmem.1, ?_⟩
  obtain ⟨h2, h3⟩ := count_sandwich f n
  have hw : (0:ℝ) < W.length := Nat.cast_pos.mpr (lt_of_lt_of_le hpos h2)
  have hle : 1 - (E.length:ℝ)/W.length ≤ ((failed f n (f (n+1))).length:ℝ)/W.length := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hw, one_mul, add_comm]
    exact_mod_cast h3
  have htr := (InventoryBridge.peak_transfer (hpk _ (thick hn1 hv)) (failure f n)
    (exp_pos _).le (hsr _ hv)).trans
    ((mul_le_mul_of_nonneg_right hcb (exp_pos _).le).trans hab)
  exact hle.trans htr

#print axioms absorb_strong
#print axioms rare_of_strong
#print axioms enumeration_of_strong
end Superlinear
