import Counting.Relative.FineTiltDepth

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology Classical
open LMScale (base base_large base_pow)
open Layers Marks MarkTilt
variable {K n H m S R : ℕ} {c d ε v : ℝ} {E : Set ℝ}

lemma tilt_ready (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ K in atTop, ∃ R, TiltRange K R c ∧ R < K ∧ 4 ≤ c*log K ∧
       ∀ H : ℕ, ε*scale K ≤ H → 2*(R*K) ≤ H := by
  obtain ⟨R,hR⟩ := exists_nat_gt ((c+6)/c)
  have hr := (div_lt_iff₀ hc).mp hR
  have hR1 : 1 ≤ R := by
    by_contra h
    rw [show R = 0 by omega,Nat.cast_zero] at hr
    linarith
  filter_upwards [eventually_ge_atTop 30,eventually_gt_atTop R,
    log_limit.eventually (eventually_ge_atTop 12000000),
    log_limit.eventually (eventually_ge_atTop (4/c)),
    log_limit.eventually (eventually_ge_atTop c),
    log_limit.eventually (eventually_ge_atTop (R:ℝ)),
    (unit_limit 2).eventually (eventually_ge_atTop (2*R/ε))] with K hk hK hl h4 h1 h2 hu
  have hb : log K ≤ LMScale.base K := by nlinarith [base_large K hl]
  refine ⟨R,⟨hk,hl,hR1,h2.trans hb,hc,h1.trans hb,by linarith⟩,hK,
    by linarith [(div_le_iff₀ hc).mp h4],?_⟩
  intro H hH
  apply (Nat.cast_le (α:=ℝ)).mp
  apply le_trans _ hH
  rw [show scale K = (K:ℝ)*unit 2 K by unfold scale loss unit; ring]
  push_cast
  linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp hu) (Nat.cast_nonneg (α:=ℝ) K)]

lemma tilt_opt (hd : 0 < d) : ∃ c : ℝ, 0 < c ∧
    π^2/6/c + (c-1)*d = π^2/6-rateFn d := by
  let z := π^2/6
  have hz : 0 < z := by unfold z; positivity
  refine ⟨√z/√d,by positivity,?_⟩
  change z/(√z/√d) + (√z/√d-1)*d = z-(√d-√z)^2
  have hz' : z/(√z/√d) = √z*√d := by
    field_simp
    linear_combination -√d * sq_sqrt hz.le
  have hd' : √z/√d*d = √z*√d := by
    field_simp
    linear_combination -√z * sq_sqrt hd.le
  linarith [sq_sqrt hz.le,sq_sqrt hd.le]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.tilt_ready
#print axioms RulerInterval.Relative.Fine.tilt_opt
