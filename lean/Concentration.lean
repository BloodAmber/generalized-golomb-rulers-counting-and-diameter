import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exponential Supermartingale and Joint Tail Bounds (README.md, Section 3)

This file independently formalizes the exponential supermartingale concentration
estimate used in Section 3 ("All distance constraints at once — Above 2K") of
`README.md`, on an arbitrary finite probability space equipped with a discrete
filtration.

## Main results

For general bounded adapted increments `0 ≤ X t ω ≤ b` (`b > 0`) and predictable
conditional-mean upper bounds `p t` satisfying `E[X_t | F_t] ≤ p_t`:

1. `expSupermartingale_expect_le_one`: for every `lam ≥ 0`,
   `E[exp(lam * ∑_{t < n} X_t - ((exp(lam * b) - 1) / b) * ∑_{t < n} p_t)] ≤ 1`.
2. `joint_tail_bound_exp`: for every `lam ≥ 0`, `u`, `v`,
   `P(∑ X_t ≥ u ∧ ∑ p_t ≤ v) ≤ exp(-lam * u + ((exp(lam * b) - 1) / b) * v)`.
3. `joint_tail_bound_bennett`: for `0 < v ≤ u`, optimizing `lam = (1/b) * log(u/v)`,
   `P(∑ X_t ≥ u ∧ ∑ p_t ≤ v) ≤ exp(-(u * log(u/v) - u + v) / b)`.
4. `joint_tail_bound_quadratic`: for `0 < v` and `0 ≤ η`,
   `P(∑ X_t ≥ (1 + η) * v ∧ ∑ p_t ≤ v) ≤ exp(-(3 * η^2 * v) / (2 * (3 + η) * b))`.
5. `section3_joint_tail_bound` & `indicator_section3_joint_tail_bound`:
   specializations to `[0, 1]`-valued increments and `{0, 1}` indicators with
   `η = δ / 4` (`0 ≤ δ ≤ 1`), yielding
   `P(∑ I_t ≥ (1 + δ / 4) * v ∧ ∑ p_t ≤ v) ≤ exp(-(3 / 104) * δ^2 * v)`.
-/

namespace RulerConcentration

open Finset BigOperators

/-! ## 1. Elementary exponential and Bennett/Chernoff inequalities -/

/-- The cumulant-generating factor `ψ_b(λ) = (exp(λ b) - 1) / b` for increments in `[0, b]`. -/
noncomputable def psi (b lam : ℝ) : ℝ :=
  (Real.exp (lam * b) - 1) / b

lemma psi_one (lam : ℝ) : psi 1 lam = Real.exp lam - 1 := by
  simp [psi]

lemma psi_nonneg {b lam : ℝ} (hb : 0 < b) (hlam : 0 ≤ lam) : 0 ≤ psi b lam := by
  unfold psi
  apply div_nonneg _ hb.le
  have h0 : 0 ≤ lam * b := mul_nonneg hlam hb.le
  linarith [Real.one_le_exp h0]

/-- Convexity of `exp` on `[0, 1]`: `exp(λ x) ≤ 1 + (exp λ - 1) x` for `x ∈ [0, 1]`. -/
lemma exp_mul_le_linear_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (lam : ℝ) :
    Real.exp (lam * x) ≤ 1 + (Real.exp lam - 1) * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ lam)
    (sub_nonneg.mpr hx1) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have harg : x * lam = lam * x := mul_comm x lam
  rw [harg] at hconv
  linarith

/-- Convexity of `exp` on `[0, b]`: `exp(λ x) ≤ 1 + ψ_b(λ) x` for `x ∈ [0, b]` and `b > 0`. -/
lemma exp_mul_le_linear_bounded {b x : ℝ} (hb : 0 < b) (hx0 : 0 ≤ x) (hxb : x ≤ b) (lam : ℝ) :
    Real.exp (lam * x) ≤ 1 + psi b lam * x := by
  have hu0 : 0 ≤ x / b := div_nonneg hx0 hb.le
  have hu1 : x / b ≤ 1 := (div_le_one hb).mpr hxb
  have h := exp_mul_le_linear_unit hu0 hu1 (lam * b)
  have harg : lam * b * (x / b) = lam * x := by field_simp [hb.ne']; ring
  rw [harg] at h
  have hrhs : (Real.exp (lam * b) - 1) * (x / b) = psi b lam * x := by
    unfold psi
    ring
  linarith

/-- Sharp Bennett/Bernstein quadratic lower bound for the Poisson KL rate function:
    `(1 + η) log(1 + η) - η ≥ 3 η² / (2 (3 + η))` for all `η ≥ 0`. -/
lemma kl_rate_ge_quadratic {η : ℝ} (hη : 0 ≤ η) :
    3 * η ^ 2 / (2 * (3 + η)) ≤ (1 + η) * Real.log (1 + η) - η := by
  let g : ℝ → ℝ := fun x => (1 + x) * Real.log (1 + x) - x - 3 * x ^ 2 / (2 * (3 + x))
  let dg : ℝ → ℝ := fun x => Real.log (1 + x) - 3 * x * (6 + x) / (2 * (3 + x) ^ 2)
  have hdg : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt g (dg x) x := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := hx
    have h1 : 1 + x ≠ 0 := by linarith
    have h3 : 3 + x ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun t => 1 + t) 1 x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
    have hd_log : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa [div_eq_mul_inv] using (Real.hasDerivAt_log h1).comp x hd1
    have hd_prod : HasDerivAt (fun t => (1 + t) * Real.log (1 + t))
        (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x))) x :=
      hd1.mul hd_log
    have hd_num : HasDerivAt (fun t => 3 * t ^ 2) (6 * x) x := by
      have := (hasDerivAt_pow 2 x).const_mul (3 : ℝ)
      convert this using 1
      ring
    have hd_den : HasDerivAt (fun t => 2 * (3 + t)) 2 x := by
      have := ((hasDerivAt_const x (3 : ℝ)).add (hasDerivAt_id x)).const_mul (2 : ℝ)
      convert this using 1
      ring
    have hd_quot : HasDerivAt (fun t => 3 * t ^ 2 / (2 * (3 + t)))
        ((6 * x * (2 * (3 + x)) - 3 * x ^ 2 * 2) / (2 * (3 + x)) ^ 2) x :=
      hd_num.div hd_den (by positivity)
    have hcomb := (hd_prod.sub (hasDerivAt_id x)).sub hd_quot
    convert hcomb using 1
    dsimp [dg]
    field_simp [h1, h3]
    ring
  have hddg : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt dg (1 / (1 + x) - 27 / (3 + x) ^ 3) x := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := hx
    have h1 : 1 + x ≠ 0 := by linarith
    have h3 : 3 + x ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun t => 1 + t) 1 x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
    have hd_log : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa [div_eq_mul_inv] using (Real.hasDerivAt_log h1).comp x hd1
    have hd_num : HasDerivAt (fun t => 3 * t * (6 + t)) (18 + 6 * x) x := by
      have hA : HasDerivAt (fun t => 3 * t) 3 x := by
        simpa using (hasDerivAt_id x).const_mul (3 : ℝ)
      have hB : HasDerivAt (fun t => 6 + t) 1 x := by
        simpa using (hasDerivAt_const x (6 : ℝ)).add (hasDerivAt_id x)
      convert hA.mul hB using 1
      ring
    have hd_den : HasDerivAt (fun t => 2 * (3 + t) ^ 2) (4 * (3 + x)) x := by
      have h3t : HasDerivAt (fun t => 3 + t) 1 x := by
        simpa using (hasDerivAt_const x (3 : ℝ)).add (hasDerivAt_id x)
      have hsq : HasDerivAt (fun t => (3 + t) ^ 2) (2 * (3 + x) ^ 1 * 1) x :=
        h3t.pow 2
      convert hsq.const_mul (2 : ℝ) using 1
      ring
    have hd_quot : HasDerivAt (fun t => 3 * t * (6 + t) / (2 * (3 + t) ^ 2))
        (((18 + 6 * x) * (2 * (3 + x) ^ 2) - 3 * x * (6 + x) * (4 * (3 + x))) /
          (2 * (3 + x) ^ 2) ^ 2) x :=
      hd_num.div hd_den (by positivity)
    convert hd_log.sub hd_quot using 1
    field_simp [h1, h3]
    ring
  have hdg_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) η, 0 ≤ dg x :=
    image_le_of_deriv_right_le_deriv_boundary
      (f := fun _ => (0 : ℝ)) (f' := fun _ => (0 : ℝ))
      (B := dg) (B' := fun x => 1 / (1 + x) - 27 / (3 + x) ^ 3)
      (a := 0) (b := η)
      continuousOn_const
      (fun x _ => (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt)
      (by simp [dg])
      (fun x hx => (hddg x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hddg x hx.1).hasDerivWithinAt)
      (fun x hx => by
        have hx0 : (0 : ℝ) ≤ x := hx.1
        have hpos1 : (0 : ℝ) < 1 + x := by linarith
        have hpos3 : (0 : ℝ) < 3 + x := by linarith
        rw [sub_nonneg, div_le_div_iff₀ (pow_pos hpos3 3) hpos1]
        nlinarith [sq_nonneg x])
  have hg_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) η, 0 ≤ g x :=
    image_le_of_deriv_right_le_deriv_boundary
      (f := fun _ => (0 : ℝ)) (f' := fun _ => (0 : ℝ))
      (B := g) (B' := dg)
      (a := 0) (b := η)
      continuousOn_const
      (fun x _ => (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt)
      (by simp [g])
      (fun x hx => (hdg x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hdg x hx.1).hasDerivWithinAt)
      (fun x hx => hdg_nonneg x (Set.Ico_subset_Icc_self hx))
  have hge : 0 ≤ g η := hg_nonneg η ⟨hη, le_rfl⟩
  dsimp [g] at hge
  linarith

/-! ## 2. Finite probability spaces, filtrations, and conditional expectation -/

/-- A finite probability space on a `Fintype Ω` given by nonnegative point masses summing to `1`. -/
structure FinProb (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ w ω
  sum_eq_one : ∑ ω, w ω = 1

namespace FinProb

variable {Ω : Type*} [Fintype Ω] (P : FinProb Ω)

/-- Expectation of a real-valued random variable on `P`. -/
def expect (f : Ω → ℝ) : ℝ :=
  ∑ ω, P.w ω * f ω

/-- Probability of an event `A : Ω → Prop`. -/
noncomputable def prob (A : Ω → Prop) : ℝ :=
  letI := Classical.decPred A
  ∑ ω ∈ Finset.univ.filter A, P.w ω

/-- Probability of the fiber `{ω | H ω = h}` of a history map `H : Ω → α`. -/
noncomputable def fiberProb {α : Type*} (H : Ω → α) (h : α) : ℝ :=
  P.prob (fun ω => H ω = h)

/-- Conditional expectation `E[f | H = h]` on the fiber `{ω | H ω = h}`. -/
noncomputable def condExpect {α : Type*} (H : Ω → α) (h : α) (f : Ω → ℝ) : ℝ :=
  letI := Classical.decEq α
  (∑ ω ∈ Finset.univ.filter (fun ω => H ω = h), P.w ω * f ω) / P.fiberProb H h

/-- Conditional probability `P(E | H = h)` of a predicate `E : Ω → Prop`. -/
noncomputable def condProb {α : Type*} (H : Ω → α) (h : α) (E : Ω → Prop) : ℝ :=
  letI := Classical.decPred E
  P.condExpect H h (fun ω => if E ω then (1 : ℝ) else 0)

lemma expect_const (c : ℝ) : P.expect (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, P.sum_eq_one, one_mul]

lemma expect_one : P.expect (fun _ => (1 : ℝ)) = 1 :=
  P.expect_const 1

lemma fiberProb_nonneg {α : Type*} (H : Ω → α) (h : α) : 0 ≤ P.fiberProb H h := by
  classical
  unfold fiberProb prob
  exact Finset.sum_nonneg (fun ω _ => P.nonneg ω)

/-- Markov's inequality on a finite probability space. -/
theorem markov_le {f : Ω → ℝ} {A : Ω → Prop} {c : ℝ}
    (hf : ∀ ω, 0 ≤ f ω) (hA : ∀ ω, A ω → c ≤ f ω) :
    P.prob A * c ≤ P.expect f := by
  classical
  unfold prob expect
  rw [Finset.sum_mul]
  calc
    ∑ ω ∈ Finset.univ.filter A, P.w ω * c
        ≤ ∑ ω ∈ Finset.univ.filter A, P.w ω * f ω := by
          apply Finset.sum_le_sum
          intro ω hω
          exact mul_le_mul_of_nonneg_left (hA ω (Finset.mem_filter.mp hω).2) (P.nonneg ω)
    _ ≤ ∑ ω ∈ Finset.univ, P.w ω * f ω := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro ω
          exact mul_nonneg (P.nonneg ω) (hf ω)

/-- Equivalence between conditional expectation control `E[X | H = H ω₀] ≤ p ω₀` on
    positive-probability fibers and the fiberwise weighted sum inequality. -/
lemma fiber_sum_le_of_condExpect_le {α : Type*} (H : Ω → α) (X p : Ω → ℝ)
    (hp_meas : ∀ ω₁ ω₂, H ω₁ = H ω₂ → p ω₁ = p ω₂)
    (hcond : ∀ ω₀, 0 < P.fiberProb H (H ω₀) → P.condExpect H (H ω₀) X ≤ p ω₀)
    (h : α) :
    letI := Classical.decEq α
    ∑ ω ∈ Finset.univ.filter (fun ω => H ω = h), P.w ω * X ω ≤
      ∑ ω ∈ Finset.univ.filter (fun ω => H ω = h), P.w ω * p ω := by
  classical
  by_cases hpos : 0 < P.fiberProb H h
  · have hne : (Finset.univ.filter (fun ω => H ω = h)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hzero : P.fiberProb H h = 0 := by
        unfold fiberProb prob
        simp [hempty]
      linarith
    rcases hne with ⟨ω₀, hω₀⟩
    have hHω₀ : H ω₀ = h := (Finset.mem_filter.mp hω₀).2
    have hc := hcond ω₀ (by simpa [hHω₀] using hpos)
    rw [hHω₀] at hc
    unfold condExpect at hc
    have hmul := (div_le_iff₀ hpos).mp hc
    have hrhs : P.fiberProb H h * p ω₀ =
        ∑ ω ∈ Finset.univ.filter (fun ω => H ω = h), P.w ω * p ω := by
      unfold fiberProb prob
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ω hω
      have hHω : H ω = h := (Finset.mem_filter.mp hω).2
      rw [hp_meas ω ω₀ (hHω.trans hHω₀.symm)]
    have hmul' : ∑ ω ∈ Finset.univ.filter (fun ω => H ω = h), P.w ω * X ω ≤
        P.fiberProb H h * p ω₀ := by
      simpa [mul_comm] using hmul
    linarith
  · have hzero : P.fiberProb H h = 0 := le_antisymm (not_lt.mp hpos) (P.fiberProb_nonneg H h)
    have hw_zero : ∀ ω ∈ Finset.univ.filter (fun ω => H ω = h), P.w ω = 0 := by
      intro ω hω
      have hsum : ∑ x ∈ Finset.univ.filter (fun x => H x = h), P.w x = 0 := by
        simpa [fiberProb, prob] using hzero
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => P.nonneg x)).mp hsum ω hω
    have hL : ∑ ω ∈ Finset.univ.filter (fun ω => H ω = h), P.w ω * X ω = 0 :=
      Finset.sum_eq_zero (fun ω hω => by simp [hw_zero ω hω])
    have hR : ∑ ω ∈ Finset.univ.filter (fun ω => H ω = h), P.w ω * p ω = 0 :=
      Finset.sum_eq_zero (fun ω hω => by simp [hw_zero ω hω])
    linarith

end FinProb

/-- A discrete-time filtration on `Ω` represented by refining history maps `proj t : Ω → Hist t`. -/
structure Filtration (Ω : Type*) where
  Hist : ℕ → Type*
  proj : (t : ℕ) → Ω → Hist t
  refines : ∀ t ω₁ ω₂, proj (t + 1) ω₁ = proj (t + 1) ω₂ → proj t ω₁ = proj t ω₂

namespace Filtration

variable {Ω : Type*} (F : Filtration Ω)

lemma proj_eq_of_le {s t : ℕ} (hst : s ≤ t) {ω₁ ω₂ : Ω}
    (h : F.proj t ω₁ = F.proj t ω₂) : F.proj s ω₁ = F.proj s ω₂ := by
  induction t with
  | zero =>
    have hs : s = 0 := Nat.le_zero.mp hst
    subst hs
    exact h
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hst with rfl | hlt
    · exact h
    · exact ih (Nat.lt_succ_iff.mp hlt) (F.refines k ω₁ ω₂ h)

/-- `f : Ω → ℝ` is `F_t`-measurable if it is constant on fibers of `F.proj t`. -/
def MeasurableAt (t : ℕ) (f : Ω → ℝ) : Prop :=
  ∀ ω₁ ω₂, F.proj t ω₁ = F.proj t ω₂ → f ω₁ = f ω₂

lemma measurableAt_of_le {s t : ℕ} (hst : s ≤ t) {f : Ω → ℝ}
    (hf : F.MeasurableAt s f) : F.MeasurableAt t f :=
  fun ω₁ ω₂ h => hf ω₁ ω₂ (F.proj_eq_of_le hst h)

end Filtration

/-! ## 3. Exponential supermartingale for general bounded increments -/

/-- The exponential supermartingale at time `t`:
    `M_t(ω) = exp(λ ∑_{s < t} X_s(ω) - ψ_b(λ) ∑_{s < t} p_s(ω))`. -/
noncomputable def expSupermartingale {Ω : Type*} (X p : ℕ → Ω → ℝ) (b lam : ℝ)
    (t : ℕ) (ω : Ω) : ℝ :=
  Real.exp (lam * (∑ s ∈ Finset.range t, X s ω) - psi b lam * (∑ s ∈ Finset.range t, p s ω))

lemma expSupermartingale_zero {Ω : Type*} (X p : ℕ → Ω → ℝ) (b lam : ℝ) (ω : Ω) :
    expSupermartingale X p b lam 0 ω = 1 := by
  simp [expSupermartingale]

lemma expSupermartingale_pos {Ω : Type*} (X p : ℕ → Ω → ℝ) (b lam : ℝ) (t : ℕ) (ω : Ω) :
    0 < expSupermartingale X p b lam t ω :=
  Real.exp_pos _

lemma expSupermartingale_succ {Ω : Type*} (X p : ℕ → Ω → ℝ) (b lam : ℝ) (t : ℕ) (ω : Ω) :
    expSupermartingale X p b lam (t + 1) ω =
      expSupermartingale X p b lam t ω *
        Real.exp (- psi b lam * p t ω) * Real.exp (lam * X t ω) := by
  unfold expSupermartingale
  rw [Finset.sum_range_succ, Finset.sum_range_succ, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

lemma expSupermartingale_measurableAt {Ω : Type*} (F : Filtration Ω)
    (X p : ℕ → Ω → ℝ) (b lam : ℝ) (t : ℕ)
    (hX_adapt : ∀ s < t, F.MeasurableAt (s + 1) (X s))
    (hp_pred : ∀ s < t, F.MeasurableAt s (p s)) :
    F.MeasurableAt t (expSupermartingale X p b lam t) := by
  intro ω₁ ω₂ hproj
  unfold expSupermartingale
  congr 1
  have hsumX : ∑ s ∈ Finset.range t, X s ω₁ = ∑ s ∈ Finset.range t, X s ω₂ := by
    apply Finset.sum_congr rfl
    intro s hs
    have hst : s < t := Finset.mem_range.mp hs
    exact F.measurableAt_of_le (Nat.succ_le_of_lt hst) (hX_adapt s hst) ω₁ ω₂ hproj
  have hsump : ∑ s ∈ Finset.range t, p s ω₁ = ∑ s ∈ Finset.range t, p s ω₂ := by
    apply Finset.sum_congr rfl
    intro s hs
    have hst : s < t := Finset.mem_range.mp hs
    exact F.measurableAt_of_le (Nat.le_of_lt hst) (hp_pred s hst) ω₁ ω₂ hproj
  rw [hsumX, hsump]

/-- One-step supermartingale inequality: conditioning on `F_t`,
    `E[M_{t+1}] ≤ E[M_t]`. -/
theorem expSupermartingale_step_le {Ω : Type*} [Fintype Ω]
    (P : FinProb Ω) (F : Filtration Ω) (X p : ℕ → Ω → ℝ)
    {b lam : ℝ} (hb : 0 < b) (hlam : 0 ≤ lam) (t : ℕ)
    (hM_meas : F.MeasurableAt t (expSupermartingale X p b lam t))
    (hp_meas : F.MeasurableAt t (p t))
    (hX_nonneg : ∀ ω, 0 ≤ X t ω)
    (hX_le : ∀ ω, X t ω ≤ b)
    (hcond : ∀ ω₀, 0 < P.fiberProb (F.proj t) (F.proj t ω₀) →
      P.condExpect (F.proj t) (F.proj t ω₀) (X t) ≤ p t ω₀) :
    P.expect (expSupermartingale X p b lam (t + 1)) ≤
      P.expect (expSupermartingale X p b lam t) := by
  classical
  have hpsi : 0 ≤ psi b lam := psi_nonneg hb hlam
  unfold FinProb.expect
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.image (F.proj t)) (g := F.proj t)
      (fun ω _ => Finset.mem_image_of_mem _ (Finset.mem_univ ω))]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.image (F.proj t)) (g := F.proj t)
      (fun ω _ => Finset.mem_image_of_mem _ (Finset.mem_univ ω))]
  apply Finset.sum_le_sum
  intro h hh
  rcases Finset.mem_image.mp hh with ⟨ω₀, _, hHω₀⟩
  let E := Finset.univ.filter (fun ω => F.proj t ω = h)
  let m₀ := expSupermartingale X p b lam t ω₀
  let q₀ := p t ω₀
  have hm₀_nonneg : 0 ≤ m₀ := (expSupermartingale_pos X p b lam t ω₀).le
  have hfactor_lhs :
      ∑ ω ∈ E, P.w ω * expSupermartingale X p b lam (t + 1) ω =
        (m₀ * Real.exp (- psi b lam * q₀)) *
          ∑ ω ∈ E, P.w ω * Real.exp (lam * X t ω) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω hω
    have hHω : F.proj t ω = F.proj t ω₀ := (Finset.mem_filter.mp hω).2.trans hHω₀.symm
    rw [expSupermartingale_succ, hM_meas ω ω₀ hHω, hp_meas ω ω₀ hHω]
    ring
  have hfactor_rhs :
      ∑ ω ∈ E, P.w ω * expSupermartingale X p b lam t ω =
        m₀ * ∑ ω ∈ E, P.w ω := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω hω
    have hHω : F.proj t ω = F.proj t ω₀ := (Finset.mem_filter.mp hω).2.trans hHω₀.symm
    rw [hM_meas ω ω₀ hHω]
    ring
  have hfiber_exp :
      ∑ ω ∈ E, P.w ω * Real.exp (lam * X t ω) ≤
        Real.exp (psi b lam * q₀) * ∑ ω ∈ E, P.w ω := by
    have hlin :
        ∑ ω ∈ E, P.w ω * Real.exp (lam * X t ω) ≤
          ∑ ω ∈ E, P.w ω * (1 + psi b lam * X t ω) := by
      apply Finset.sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left
        (exp_mul_le_linear_bounded hb (hX_nonneg ω) (hX_le ω) lam) (P.nonneg ω)
    have hsplit :
        ∑ ω ∈ E, P.w ω * (1 + psi b lam * X t ω) =
          (∑ ω ∈ E, P.w ω) + psi b lam * (∑ ω ∈ E, P.w ω * X t ω) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro ω _
      ring
    have hcond_sum :
        ∑ ω ∈ E, P.w ω * X t ω ≤ ∑ ω ∈ E, P.w ω * p t ω :=
      P.fiber_sum_le_of_condExpect_le (F.proj t) (X t) (p t) hp_meas hcond h
    have hp_const : ∑ ω ∈ E, P.w ω * p t ω = q₀ * ∑ ω ∈ E, P.w ω := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω hω
      have hHω : F.proj t ω = F.proj t ω₀ := (Finset.mem_filter.mp hω).2.trans hHω₀.symm
      rw [hp_meas ω ω₀ hHω]
      ring
    have hsum_nonneg : 0 ≤ ∑ ω ∈ E, P.w ω :=
      Finset.sum_nonneg (fun ω _ => P.nonneg ω)
    calc
      ∑ ω ∈ E, P.w ω * Real.exp (lam * X t ω)
          ≤ (∑ ω ∈ E, P.w ω) + psi b lam * (∑ ω ∈ E, P.w ω * X t ω) := by linarith
      _ ≤ (∑ ω ∈ E, P.w ω) + psi b lam * (q₀ * ∑ ω ∈ E, P.w ω) := by
            linarith [mul_le_mul_of_nonneg_left (hcond_sum.trans_eq hp_const) hpsi]
      _ = (1 + psi b lam * q₀) * ∑ ω ∈ E, P.w ω := by ring
      _ ≤ Real.exp (psi b lam * q₀) * ∑ ω ∈ E, P.w ω := by
            apply mul_le_mul_of_nonneg_right _ hsum_nonneg
            linarith [Real.add_one_le_exp (psi b lam * q₀)]
  show ∑ ω ∈ E, P.w ω * expSupermartingale X p b lam (t + 1) ω ≤
    ∑ ω ∈ E, P.w ω * expSupermartingale X p b lam t ω
  rw [hfactor_lhs, hfactor_rhs]
  have hcoef_nonneg : 0 ≤ m₀ * Real.exp (- psi b lam * q₀) :=
    mul_nonneg hm₀_nonneg (Real.exp_pos _).le
  calc
    (m₀ * Real.exp (- psi b lam * q₀)) * ∑ ω ∈ E, P.w ω * Real.exp (lam * X t ω)
        ≤ (m₀ * Real.exp (- psi b lam * q₀)) * (Real.exp (psi b lam * q₀) * ∑ ω ∈ E, P.w ω) :=
          mul_le_mul_of_nonneg_left hfiber_exp hcoef_nonneg
    _ = m₀ * (Real.exp (- psi b lam * q₀) * Real.exp (psi b lam * q₀)) * ∑ ω ∈ E, P.w ω := by
          ring
    _ = m₀ * ∑ ω ∈ E, P.w ω := by
          rw [← Real.exp_add]
          simp

/-- Iterated conditioning bound: under adapted bounded increments `0 ≤ X_t ≤ b` and
    predictable conditional-mean control `E[X_t | F_t] ≤ p_t`, the exponential
    supermartingale has expectation at most `1`. -/
theorem expSupermartingale_expect_le_one {Ω : Type*} [Fintype Ω]
    (P : FinProb Ω) (F : Filtration Ω) (X p : ℕ → Ω → ℝ)
    {b lam : ℝ} (hb : 0 < b) (hlam : 0 ≤ lam) (n : ℕ)
    (hX_adapt : ∀ t < n, F.MeasurableAt (t + 1) (X t))
    (hp_pred : ∀ t < n, F.MeasurableAt t (p t))
    (hX_nonneg : ∀ t < n, ∀ ω, 0 ≤ X t ω)
    (hX_le : ∀ t < n, ∀ ω, X t ω ≤ b)
    (hcond : ∀ t < n, ∀ ω₀, 0 < P.fiberProb (F.proj t) (F.proj t ω₀) →
      P.condExpect (F.proj t) (F.proj t ω₀) (X t) ≤ p t ω₀) :
    P.expect (expSupermartingale X p b lam n) ≤ 1 := by
  induction n with
  | zero =>
    have h0 : expSupermartingale X p b lam 0 = fun _ => 1 := by
      funext ω
      exact expSupermartingale_zero X p b lam ω
    rw [h0, P.expect_one]
  | succ k ih =>
    have hstep := expSupermartingale_step_le P F X p hb hlam k
      (expSupermartingale_measurableAt F X p b lam k
        (fun s hs => hX_adapt s (Nat.lt_succ_of_lt hs))
        (fun s hs => hp_pred s (Nat.lt_succ_of_lt hs)))
      (hp_pred k (Nat.lt_succ_self k))
      (hX_nonneg k (Nat.lt_succ_self k))
      (hX_le k (Nat.lt_succ_self k))
      (hcond k (Nat.lt_succ_self k))
    have hprev := ih
      (fun t ht => hX_adapt t (Nat.lt_succ_of_lt ht))
      (fun t ht => hp_pred t (Nat.lt_succ_of_lt ht))
      (fun t ht => hX_nonneg t (Nat.lt_succ_of_lt ht))
      (fun t ht => hX_le t (Nat.lt_succ_of_lt ht))
      (fun t ht => hcond t (Nat.lt_succ_of_lt ht))
    exact hstep.trans hprev

/-! ## 4. Joint tail bounds for `∑ X_t ≥ u ∧ ∑ p_t ≤ v` -/

/-- General exponential Markov joint tail bound for bounded increments `0 ≤ X_t ≤ b`. -/
theorem joint_tail_bound_exp {Ω : Type*} [Fintype Ω]
    (P : FinProb Ω) (F : Filtration Ω) (X p : ℕ → Ω → ℝ)
    {b lam u v : ℝ} (hb : 0 < b) (hlam : 0 ≤ lam) (n : ℕ)
    (hX_adapt : ∀ t < n, F.MeasurableAt (t + 1) (X t))
    (hp_pred : ∀ t < n, F.MeasurableAt t (p t))
    (hX_nonneg : ∀ t < n, ∀ ω, 0 ≤ X t ω)
    (hX_le : ∀ t < n, ∀ ω, X t ω ≤ b)
    (hcond : ∀ t < n, ∀ ω₀, 0 < P.fiberProb (F.proj t) (F.proj t ω₀) →
      P.condExpect (F.proj t) (F.proj t ω₀) (X t) ≤ p t ω₀) :
    P.prob (fun ω =>
        u ≤ ∑ t ∈ Finset.range n, X t ω ∧ ∑ t ∈ Finset.range n, p t ω ≤ v) ≤
      Real.exp (- lam * u + psi b lam * v) := by
  have hpsi : 0 ≤ psi b lam := psi_nonneg hb hlam
  have hexp_le : P.expect (expSupermartingale X p b lam n) ≤ 1 :=
    expSupermartingale_expect_le_one P F X p hb hlam n
      hX_adapt hp_pred hX_nonneg hX_le hcond
  have hmarkov := P.markov_le
    (f := expSupermartingale X p b lam n)
    (A := fun ω => u ≤ ∑ t ∈ Finset.range n, X t ω ∧ ∑ t ∈ Finset.range n, p t ω ≤ v)
    (c := Real.exp (lam * u - psi b lam * v))
    (fun ω => (expSupermartingale_pos X p b lam n ω).le)
    (fun ω hω => by
      unfold expSupermartingale
      apply Real.exp_le_exp.mpr
      have h1 : lam * u ≤ lam * ∑ t ∈ Finset.range n, X t ω :=
        mul_le_mul_of_nonneg_left hω.1 hlam
      have h2 : psi b lam * ∑ t ∈ Finset.range n, p t ω ≤ psi b lam * v :=
        mul_le_mul_of_nonneg_left hω.2 hpsi
      linarith)
  have hcomb :
      P.prob (fun ω =>
          u ≤ ∑ t ∈ Finset.range n, X t ω ∧ ∑ t ∈ Finset.range n, p t ω ≤ v) *
        Real.exp (lam * u - psi b lam * v) ≤ 1 :=
    hmarkov.trans hexp_le
  have hpos : 0 < Real.exp (lam * u - psi b lam * v) := Real.exp_pos _
  have hdiv :
      P.prob (fun ω =>
          u ≤ ∑ t ∈ Finset.range n, X t ω ∧ ∑ t ∈ Finset.range n, p t ω ≤ v) ≤
        1 / Real.exp (lam * u - psi b lam * v) :=
    (le_div_iff₀ hpos).mpr hcomb
  calc
    P.prob (fun ω =>
        u ≤ ∑ t ∈ Finset.range n, X t ω ∧ ∑ t ∈ Finset.range n, p t ω ≤ v)
        ≤ 1 / Real.exp (lam * u - psi b lam * v) := hdiv
    _ = Real.exp (-(lam * u - psi b lam * v)) := by rw [one_div, Real.exp_neg]
    _ = Real.exp (- lam * u + psi b lam * v) := by congr 1; ring

/-- Optimized Bennett/Poisson joint tail bound for `0 ≤ X_t ≤ b` and `0 < v ≤ u`,
    choosing `λ = (1 / b) * log (u / v)`. -/
theorem joint_tail_bound_bennett {Ω : Type*} [Fintype Ω]
    (P : FinProb Ω) (F : Filtration Ω) (X p : ℕ → Ω → ℝ)
    {b u v : ℝ} (hb : 0 < b) (hv : 0 < v) (hvu : v ≤ u) (n : ℕ)
    (hX_adapt : ∀ t < n, F.MeasurableAt (t + 1) (X t))
    (hp_pred : ∀ t < n, F.MeasurableAt t (p t))
    (hX_nonneg : ∀ t < n, ∀ ω, 0 ≤ X t ω)
    (hX_le : ∀ t < n, ∀ ω, X t ω ≤ b)
    (hcond : ∀ t < n, ∀ ω₀, 0 < P.fiberProb (F.proj t) (F.proj t ω₀) →
      P.condExpect (F.proj t) (F.proj t ω₀) (X t) ≤ p t ω₀) :
    P.prob (fun ω =>
        u ≤ ∑ t ∈ Finset.range n, X t ω ∧ ∑ t ∈ Finset.range n, p t ω ≤ v) ≤
      Real.exp (- (u * Real.log (u / v) - u + v) / b) := by
  let lam := Real.log (u / v) / b
  have huv_ge_one : 1 ≤ u / v := (one_le_div hv).mpr hvu
  have huv_pos : 0 < u / v := lt_of_lt_of_le zero_lt_one huv_ge_one
  have hlam : 0 ≤ lam := div_nonneg (Real.log_nonneg huv_ge_one) hb.le
  have hbound := joint_tail_bound_exp P F X p hb hlam n (u := u) (v := v)
    hX_adapt hp_pred hX_nonneg hX_le hcond
  have harg : - lam * u + psi b lam * v = - (u * Real.log (u / v) - u + v) / b := by
    have hmul : lam * b = Real.log (u / v) := by
      dsimp [lam]
      field_simp [hb.ne']
    unfold psi
    rw [hmul, Real.exp_log huv_pos]
    dsimp [lam]
    field_simp [hb.ne', hv.ne']
    ring
  rw [harg] at hbound
  exact hbound

/-- Explicit quadratic-exponent joint tail bound for general bounded increments `0 ≤ X_t ≤ b`:
    for `0 < v` and `0 ≤ η`,
    `P(∑ X_t ≥ (1 + η) v ∧ ∑ p_t ≤ v) ≤ exp(-(3 η² v) / (2 (3 + η) b))`. -/
theorem joint_tail_bound_quadratic {Ω : Type*} [Fintype Ω]
    (P : FinProb Ω) (F : Filtration Ω) (X p : ℕ → Ω → ℝ)
    {b v η : ℝ} (hb : 0 < b) (hv : 0 < v) (hη : 0 ≤ η) (n : ℕ)
    (hX_adapt : ∀ t < n, F.MeasurableAt (t + 1) (X t))
    (hp_pred : ∀ t < n, F.MeasurableAt t (p t))
    (hX_nonneg : ∀ t < n, ∀ ω, 0 ≤ X t ω)
    (hX_le : ∀ t < n, ∀ ω, X t ω ≤ b)
    (hcond : ∀ t < n, ∀ ω₀, 0 < P.fiberProb (F.proj t) (F.proj t ω₀) →
      P.condExpect (F.proj t) (F.proj t ω₀) (X t) ≤ p t ω₀) :
    P.prob (fun ω =>
        (1 + η) * v ≤ ∑ t ∈ Finset.range n, X t ω ∧ ∑ t ∈ Finset.range n, p t ω ≤ v) ≤
      Real.exp (- (3 * η ^ 2 * v) / (2 * (3 + η) * b)) := by
  have hvu : v ≤ (1 + η) * v := by nlinarith
  have hbennett := joint_tail_bound_bennett P F X p hb hv hvu n
    hX_adapt hp_pred hX_nonneg hX_le hcond
  refine hbennett.trans (Real.exp_le_exp.mpr ?_)
  have hratio : (1 + η) * v / v = 1 + η := by field_simp [hv.ne']
  rw [hratio]
  have hkl := kl_rate_ge_quadratic hη
  have hident :
      (1 + η) * v * Real.log (1 + η) - (1 + η) * v + v =
        v * ((1 + η) * Real.log (1 + η) - η) := by ring
  rw [hident]
  have hmul : v * (3 * η ^ 2 / (2 * (3 + η))) ≤
      v * ((1 + η) * Real.log (1 + η) - η) :=
    mul_le_mul_of_nonneg_left hkl hv.le
  have hdiv : v * (3 * η ^ 2 / (2 * (3 + η))) / b ≤
      v * ((1 + η) * Real.log (1 + η) - η) / b :=
    div_le_div_of_nonneg_right hmul hb.le
  have hrewrite : - (3 * η ^ 2 * v) / (2 * (3 + η) * b) =
      - (v * (3 * η ^ 2 / (2 * (3 + η))) / b) := by
    have h3 : (3 + η) ≠ 0 := by linarith
    field_simp [hb.ne', h3]
    ring
  rw [hrewrite, neg_div]
  linarith

/-! ## 5. Specializations to `[0, 1]`-bounded increments and Section 3 (`η = δ / 4`) -/

/-- Exact Section 3 supermartingale expectation bound for `[0, 1]`-valued increments:
    `E[exp(λ ∑ X_t - (exp λ - 1) ∑ p_t)] ≤ 1`. -/
theorem unit_expSupermartingale_expect_le_one {Ω : Type*} [Fintype Ω]
    (P : FinProb Ω) (F : Filtration Ω) (X p : ℕ → Ω → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ)
    (hX_adapt : ∀ t < n, F.MeasurableAt (t + 1) (X t))
    (hp_pred : ∀ t < n, F.MeasurableAt t (p t))
    (hX_nonneg : ∀ t < n, ∀ ω, 0 ≤ X t ω)
    (hX_le : ∀ t < n, ∀ ω, X t ω ≤ 1)
    (hcond : ∀ t < n, ∀ ω₀, 0 < P.fiberProb (F.proj t) (F.proj t ω₀) →
      P.condExpect (F.proj t) (F.proj t ω₀) (X t) ≤ p t ω₀) :
    P.expect (fun ω =>
        Real.exp (lam * (∑ t ∈ Finset.range n, X t ω) -
          (Real.exp lam - 1) * (∑ t ∈ Finset.range n, p t ω))) ≤ 1 := by
  have h := expSupermartingale_expect_le_one P F X p zero_lt_one hlam n
    hX_adapt hp_pred hX_nonneg hX_le hcond
  have heq : expSupermartingale X p 1 lam n = fun ω =>
      Real.exp (lam * (∑ t ∈ Finset.range n, X t ω) -
        (Real.exp lam - 1) * (∑ t ∈ Finset.range n, p t ω)) := by
    funext ω
    simp [expSupermartingale, psi_one]
  rwa [heq] at h

/-- Section 3 joint tail bound for `[0, 1]`-valued increments with threshold `(1 + δ / 4) v`
    and `0 ≤ δ ≤ 1`:
    `P(∑ X_t ≥ (1 + δ / 4) v ∧ ∑ p_t ≤ v) ≤ exp(-(3 / 104) δ² v)`. -/
theorem section3_joint_tail_bound {Ω : Type*} [Fintype Ω]
    (P : FinProb Ω) (F : Filtration Ω) (X p : ℕ → Ω → ℝ)
    {v δ : ℝ} (hv : 0 < v) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (n : ℕ)
    (hX_adapt : ∀ t < n, F.MeasurableAt (t + 1) (X t))
    (hp_pred : ∀ t < n, F.MeasurableAt t (p t))
    (hX_nonneg : ∀ t < n, ∀ ω, 0 ≤ X t ω)
    (hX_le : ∀ t < n, ∀ ω, X t ω ≤ 1)
    (hcond : ∀ t < n, ∀ ω₀, 0 < P.fiberProb (F.proj t) (F.proj t ω₀) →
      P.condExpect (F.proj t) (F.proj t ω₀) (X t) ≤ p t ω₀) :
    P.prob (fun ω =>
        (1 + δ / 4) * v ≤ ∑ t ∈ Finset.range n, X t ω ∧ ∑ t ∈ Finset.range n, p t ω ≤ v) ≤
      Real.exp (- (3 / 104) * δ ^ 2 * v) := by
  have hη : 0 ≤ δ / 4 := by linarith
  have hq := joint_tail_bound_quadratic P F X p zero_lt_one hv hη n
    hX_adapt hp_pred hX_nonneg hX_le hcond
  refine hq.trans (Real.exp_le_exp.mpr ?_)
  have hden_pos : (0 : ℝ) < 2 * (3 + δ / 4) * 1 := by linarith
  have hden_le : 2 * (3 + δ / 4) * 1 ≤ 13 / 2 := by linarith
  have hnum_nonneg : 0 ≤ 3 * (δ / 4) ^ 2 * v := by positivity
  have hineq : 3 * (δ / 4) ^ 2 * v / (13 / 2) ≤
      3 * (δ / 4) ^ 2 * v / (2 * (3 + δ / 4) * 1) :=
    div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
  have hsimpl : 3 * (δ / 4) ^ 2 * v / (13 / 2) = (3 / 104) * δ ^ 2 * v := by ring
  rw [neg_div]
  linarith

/-- Indicator-event specialization directly matching the `{0, 1}` hits `I_t` in Section 3:
    if `I_t` is `F_{t+1}`-measurable and `P(I_t | F_t) ≤ p_t`, then
    `P(∑ I_t ≥ (1 + δ / 4) v ∧ ∑ p_t ≤ v) ≤ exp(-(3 / 104) δ² v)`. -/
theorem indicator_section3_joint_tail_bound {Ω : Type*} [Fintype Ω]
    (P : FinProb Ω) (F : Filtration Ω) (I : ℕ → Ω → Prop) (p : ℕ → Ω → ℝ)
    {v δ : ℝ} (hv : 0 < v) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (n : ℕ)
    (hI_adapt : ∀ t < n, ∀ ω₁ ω₂, F.proj (t + 1) ω₁ = F.proj (t + 1) ω₂ → (I t ω₁ ↔ I t ω₂))
    (hp_pred : ∀ t < n, F.MeasurableAt t (p t))
    (hcond : ∀ t < n, ∀ ω₀, 0 < P.fiberProb (F.proj t) (F.proj t ω₀) →
      P.condProb (F.proj t) (F.proj t ω₀) (I t) ≤ p t ω₀) :
    letI := fun t => Classical.decPred (I t)
    P.prob (fun ω =>
        (1 + δ / 4) * v ≤ ∑ t ∈ Finset.range n, (if I t ω then (1 : ℝ) else 0) ∧
          ∑ t ∈ Finset.range n, p t ω ≤ v) ≤
      Real.exp (- (3 / 104) * δ ^ 2 * v) := by
  classical
  let X : ℕ → Ω → ℝ := fun t ω => if I t ω then (1 : ℝ) else 0
  have hX_adapt : ∀ t < n, F.MeasurableAt (t + 1) (X t) := by
    intro t ht ω₁ ω₂ hproj
    dsimp [X]
    simp [hI_adapt t ht ω₁ ω₂ hproj]
  have hX_nonneg : ∀ t < n, ∀ ω, 0 ≤ X t ω := by
    intro t _ ω
    dsimp [X]
    split_ifs <;> norm_num
  have hX_le : ∀ t < n, ∀ ω, X t ω ≤ 1 := by
    intro t _ ω
    dsimp [X]
    split_ifs <;> norm_num
  have hcondX : ∀ t < n, ∀ ω₀, 0 < P.fiberProb (F.proj t) (F.proj t ω₀) →
      P.condExpect (F.proj t) (F.proj t ω₀) (X t) ≤ p t ω₀ := by
    intro t ht ω₀ hpos
    simpa [FinProb.condProb, X] using hcond t ht ω₀ hpos
  exact section3_joint_tail_bound P F X p hv hδ0 hδ1 n
    hX_adapt hp_pred hX_nonneg hX_le hcondX

#print axioms expSupermartingale_expect_le_one
#print axioms joint_tail_bound_exp
#print axioms joint_tail_bound_bennett
#print axioms joint_tail_bound_quadratic
#print axioms unit_expSupermartingale_expect_le_one
#print axioms section3_joint_tail_bound
#print axioms indicator_section3_joint_tail_bound

end RulerConcentration
