import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Probabilistic Window Total-Variation Bound via KL Chain Rule and Pinsker (optimal.md, Theorem 4)

This file independently formalizes the probabilistic core of Theorem 4 in `optimal.md`
(Section 6, "A growing window in total variation"), working directly from finite probability
tables (`p : α → ℝ` on finite types `[Fintype α]`).

## What is formalized from first principles

1. **Finite probability distributions, pushforwards, TV distance, and KL divergence**:
   - `IsProb`, `AbsCont`, `pushforward`, `tv`, `kl`.
   - `tv_nonneg`, `tv_symm`, `tv_le_one`, `tv_triangle`, and projection / data-processing
     contraction `tv_pushforward_le`.
   - `log_sum_ineq` and Gibbs' inequality `kl_nonneg`.
   - `kl_uniform_eq`: for `μ` uniform on a nonempty finite set `S`,
     `kl μ Q = (∑ x, μ x * (-Real.log (Q x))) - Real.log S.card` (the starting identity
     `D_KL(μ ‖ Q) = E_μ[-log Q(X)] - log E(n)` of Theorem 4).

2. **Pinsker's inequality (proved from scratch via elementary calculus + log-sum)**:
   - `binary_pinsker`: `2 * (a - b)^2 ≤ a * log(a / b) + (1 - a) * log((1 - a) / (1 - b))`.
   - `pinsker_sq`: `2 * (tv p q)^2 ≤ kl p q`.
   - `pinsker`: `tv p q ≤ Real.sqrt (kl p q / 2)`.

3. **Finite Jensen's inequality for `Real.sqrt`**:
   - `jensen_sqrt_weighted` (via Cauchy-Schwarz) and `jensen_sqrt_avg`.

4. **Finite path distributions, prefixes, conditionals, and exact KL chain rule**:
   - Path space `Fin m → A`, prefix projection `prefixOf`, prefix marginal `prefixDist`,
     one-step conditional distribution `condStep`, one-step expected conditional KL `stepKL`,
     and multi-step conditional block distribution `condBlock`.
   - `kl_prefix_succ`, `kl_prefix_eq_sum`, `kl_eq_sum_stepKL`:
     `kl μ Q = ∑ j ∈ Finset.range m, stepKL μ Q j`.
   - `expected_condBlock_kl_eq_sum`:
     `∑ u, prefixDist μ a u * kl (condBlock μ a L u) (condBlock Q a L u) = ∑ j ∈ Finset.Ico a (a + L), stepKL μ Q j`.
   - `expected_condBlock_tv_le` and `expected_condWindow_tv_le` (projecting a `(gap + r)`-step
     block to its last `r` letters).

5. **Finite Markov reference chain restarted from the past**:
   - `MarkovChain A`, `markovRunFrom`, `markovPathDist`.
   - `isProb_markovRunFrom`, `isProb_markovPathDist`, `prefixDist_markovPathDist`.
   - `condBlock_markovPathDist`: the conditional distribution of the next `L` letters of
     `markovPathDist mc m` given a prefix `u : Fin a → A` (`a ≥ 1`) equals the fresh run
     `markovRunFrom mc (u ⟨a - 1, _⟩) L` restarted from the last letter of `u`.
   - `expected_condWindow_tv_markov_le`: combines the chain rule, Pinsker, Jensen, TV projection,
     and the Markov restart identity.

6. **Window overlap counting and random-start average conditional TV bounds**:
   - `window_overlap_card_le`: for `s ≥ 1`, `r ≥ 1`, `r ≤ m`, every coordinate `j < m` belongs
     to at most `r + s - 1` (hence `≤ r + s`) lookback-plus-window blocks
     `[i - s + 1, i + r)` as `i` ranges over `Icc s (m - r)`.
   - `sum_window_stepKL_le`:
     `∑ i ∈ Icc s (m - r), ∑ j ∈ Ico (i - s + 1) (i + r), stepKL μ Q j ≤ (r + s - 1) * kl μ Q`.
   - `avg_condWindow_tv_markov_le`: average over valid starts `i ∈ Icc s (m - r)` of the
     expected conditional TV between the `r`-letter window under `μ` (given the past ending
     `s` steps before the window) and the last `r` letters of a fresh `(s + r - 1)`-step run
     of `Q` restarted from that past letter is bounded by
     `Real.sqrt (((r + s - 1) * kl μ Q) / (2 * (m - r - s + 1)))`.
   - `full_avg_condWindow_tv_markov_le`: average over ALL `m - r + 1` window starts
     `i ∈ range (m - r + 1)` (bounding the first `s` starts trivially by `1` via `tv ≤ 1`):
     `≤ s / (m - r + 1) + Real.sqrt (((r + s) * kl μ Q) / (2 * (m - r + 1)))`.
   - `theorem4_uniform_window_tv_bound`: specialization when `μ` is uniform on a nonempty
     set `S` of paths with pointwise upper bound `∀ x ∈ S, -Real.log (Q x) ≤ B`, giving
     `kl μ Q ≤ B - Real.log S.card` and the corresponding average conditional TV bound.

## Assumptions and remaining gaps relative to full Theorem 4 in `optimal.md`

- **Assumed as inputs to the main theorems**:
  - A finite alphabet `A`, path length `m`, window length `r ≥ 1` (`r ≤ m`), lookback `s ≥ 1`,
    a path distribution `μ` on `Fin m → A`, and a reference Markov chain `mc` on `A` such that
    `μ` is absolutely continuous with respect to `Q = markovPathDist mc m`.
  - For the quantitative specialization, an upper bound on `kl μ Q` (or a pointwise lower bound
    on `Q(x)` over the support `S` of uniform `μ`).
- **Remaining gaps (outside the scope of this file)**:
  1. Proving the entropy estimate `kl μ Q = O(m^(37/40))` from Theorem 3 (Sections 1–5 of `optimal.md`).
  2. Proving the two-step minorization / mixing bound `O(exp(-γ s))` for replacing the restarted
     initial letter `X_{i-s}` of `Q` by the stationary rounded distribution `⌈(K+1) Y_1⌉`.
  3. Constructing the step-by-step maximal coupling between the discrete chain `Q` and the
     rounded continuous chain `(⌈(K+1) Y_j⌉)` at TV cost `O((s + r) / K)`.
  4. Combining the three TV bounds via the triangle inequality and passing to the asymptotic
     limit `m → ∞` with `r = o(m^(3/40))` and `s = ⌈C log m⌉`.
-/

namespace RulerWindowTV

open Finset BigOperators

/-! ## 1. Finite probability distributions, pushforwards, TV, and KL -/

/-- A nonnegative function on a finite type summing to 1. -/
structure IsProb {α : Type*} [Fintype α] (p : α → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  sum_eq_one : ∑ x, p x = 1

/-- Absolute continuity `p ≪ q`: `p x ≠ 0 → q x ≠ 0`. -/
def AbsCont {α : Type*} (p q : α → ℝ) : Prop :=
  ∀ x, p x ≠ 0 → q x ≠ 0

lemma IsProb.le_one {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProb p) (x : α) :
    p x ≤ 1 := by
  rw [← hp.sum_eq_one]
  exact Finset.single_le_sum (fun y _ => hp.nonneg y) (Finset.mem_univ x)

lemma AbsCont.pos_of_pos {α : Type*} {p q : α → ℝ} (hq : ∀ x, 0 ≤ q x)
    (hac : AbsCont p q) {x : α} (hpx : 0 < p x) : 0 < q x := by
  exact lt_of_le_of_ne (hq x) (Ne.symm (hac x hpx.ne'))

/-- Pushforward (marginal) of a finite mass function along a map `f : α → β`. -/
def pushforward {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) (p : α → ℝ) (y : β) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => f x = y), p x

lemma pushforward_nonneg {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) {p : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (y : β) : 0 ≤ pushforward f p y :=
  Finset.sum_nonneg (fun x _ => hp x)

lemma sum_pushforward {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (p : α → ℝ) :
    ∑ y : β, pushforward f p y = ∑ x : α, p x := by
  unfold pushforward
  exact Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ (f x)) p

lemma IsProb.pushforward {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) {p : α → ℝ} (hp : IsProb p) : IsProb (pushforward f p) where
  nonneg := pushforward_nonneg f hp.nonneg
  sum_eq_one := by rw [sum_pushforward, hp.sum_eq_one]

lemma AbsCont.pushforward {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) {p q : α → ℝ} (hq : ∀ x, 0 ≤ q x)
    (hac : AbsCont p q) : AbsCont (pushforward f p) (pushforward f q) := by
  intro y hpy hqy
  apply hpy
  unfold RulerWindowTV.pushforward at hqy ⊢
  have hq0 : ∀ x ∈ Finset.univ.filter (fun x => f x = y), q x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hq x)).mp hqy
  apply Finset.sum_eq_zero
  intro x hx
  by_contra hpx
  exact hac x hpx (hq0 x hx)

/-- Total variation distance on a finite type: `TV(p, q) = (1 / 2) ∑_x |p x - q x|`. -/
noncomputable def tv {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, |p x - q x|

lemma tv_nonneg {α : Type*} [Fintype α] (p q : α → ℝ) : 0 ≤ tv p q := by
  unfold tv
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun x _ => abs_nonneg _))

lemma tv_symm {α : Type*} [Fintype α] (p q : α → ℝ) : tv p q = tv q p := by
  unfold tv
  congr 1
  exact Finset.sum_congr rfl (fun x _ => abs_sub_comm (p x) (q x))

lemma tv_le_one {α : Type*} [Fintype α] {p q : α → ℝ} (hp : IsProb p) (hq : IsProb q) :
    tv p q ≤ 1 := by
  unfold tv
  have h1 : ∑ x, |p x - q x| ≤ ∑ x, (p x + q x) := by
    apply Finset.sum_le_sum
    intro x _
    calc |p x - q x| ≤ |p x| + |q x| := abs_sub (p x) (q x)
      _ = p x + q x := by rw [abs_of_nonneg (hp.nonneg x), abs_of_nonneg (hq.nonneg x)]
  rw [Finset.sum_add_distrib, hp.sum_eq_one, hq.sum_eq_one] at h1
  linarith

lemma tv_triangle {α : Type*} [Fintype α] (p q r : α → ℝ) :
    tv p r ≤ tv p q + tv q r := by
  unfold tv
  have h : ∑ x, |p x - r x| ≤ ∑ x, (|p x - q x| + |q x - r x|) :=
    Finset.sum_le_sum (fun x _ => abs_sub_le (p x) (q x) (r x))
  rw [Finset.sum_add_distrib] at h
  linarith

/-- Data-processing / projection contraction for total variation distance. -/
lemma tv_pushforward_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (p q : α → ℝ) :
    tv (pushforward f p) (pushforward f q) ≤ tv p q := by
  unfold tv pushforward
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    ∑ y : β, |∑ x ∈ Finset.univ.filter (fun x => f x = y), p x -
        ∑ x ∈ Finset.univ.filter (fun x => f x = y), q x|
      = ∑ y : β, |∑ x ∈ Finset.univ.filter (fun x => f x = y), (p x - q x)| := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.sum_sub_distrib]
    _ ≤ ∑ y : β, ∑ x ∈ Finset.univ.filter (fun x => f x = y), |p x - q x| := by
          exact Finset.sum_le_sum (fun y _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ x : α, |p x - q x| :=
          Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ (f x)) (fun x => |p x - q x|)

/-- Representation of TV distance on the positive-difference event `{x | q x ≤ p x}`. -/
lemma tv_eq_event_diff {α : Type*} [Fintype α] [DecidableEq α] {p q : α → ℝ}
    (hp : IsProb p) (hq : IsProb q) :
    tv p q =
      (∑ x ∈ Finset.univ.filter (fun x => q x ≤ p x), p x) -
      (∑ x ∈ Finset.univ.filter (fun x => q x ≤ p x), q x) := by
  classical
  set A : Finset α := Finset.univ.filter (fun x => q x ≤ p x)
  have hsum_all : ∑ x : α, (p x - q x) = 0 := by
    rw [Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self]
  have hsplit_diff :
      ∑ x ∈ A, (p x - q x) + ∑ x ∈ Aᶜ, (p x - q x) = 0 := by
    rw [Finset.sum_add_sum_compl, hsum_all]
  have hsplit_abs :
      ∑ x : α, |p x - q x| = ∑ x ∈ A, |p x - q x| + ∑ x ∈ Aᶜ, |p x - q x| :=
    (Finset.sum_add_sum_compl A (fun x => |p x - q x|)).symm
  have hA : ∑ x ∈ A, |p x - q x| = ∑ x ∈ A, (p x - q x) := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hle : q x ≤ p x := (Finset.mem_filter.mp hx).2
    exact abs_of_nonneg (sub_nonneg.mpr hle)
  have hAc : ∑ x ∈ Aᶜ, |p x - q x| = -∑ x ∈ Aᶜ, (p x - q x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hnot : ¬ q x ≤ p x := by
      intro hle
      exact (Finset.mem_compl.mp hx) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hle⟩)
    have hlt : p x < q x := lt_of_not_ge hnot
    rw [abs_of_neg (sub_neg.mpr hlt)]
  unfold tv
  rw [hsplit_abs, hA, hAc, ← Finset.sum_sub_distrib]
  linarith

/-- Kullback-Leibler divergence `D_KL(p ‖ q) = ∑_x p(x) log(p(x) / q(x))`.
Since `0 * Real.log _ = 0`, terms with `p x = 0` vanish automatically. -/
noncomputable def kl {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ x, p x * Real.log (p x / q x)

/-- Log-sum inequality on any finite set `S`. -/
lemma log_sum_ineq {α : Type*} {S : Finset α} {p q : α → ℝ}
    (hp : ∀ x ∈ S, 0 ≤ p x) (hq : ∀ x ∈ S, 0 ≤ q x)
    (hac : ∀ x ∈ S, p x ≠ 0 → q x ≠ 0) :
    (∑ x ∈ S, p x) * Real.log ((∑ x ∈ S, p x) / (∑ x ∈ S, q x)) ≤
      ∑ x ∈ S, p x * Real.log (p x / q x) := by
  set P := ∑ x ∈ S, p x
  set Q := ∑ x ∈ S, q x
  have hP_nonneg : 0 ≤ P := Finset.sum_nonneg hp
  have hQ_nonneg : 0 ≤ Q := Finset.sum_nonneg hq
  by_cases hP0 : P = 0
  · have hp0 : ∀ x ∈ S, p x = 0 := (Finset.sum_eq_zero_iff_of_nonneg hp).mp hP0
    rw [hP0, zero_mul]
    have hsum0 : ∑ x ∈ S, p x * Real.log (p x / q x) = 0 :=
      Finset.sum_eq_zero (fun x hx => by rw [hp0 x hx, zero_mul])
    rw [hsum0]
  · have hP_pos : 0 < P := lt_of_le_of_ne hP_nonneg (Ne.symm hP0)
    have hQ_pos : 0 < Q := by
      by_contra hQ_le
      have hQ0 : Q = 0 := le_antisymm (not_lt.mp hQ_le) hQ_nonneg
      have hq0 : ∀ x ∈ S, q x = 0 := (Finset.sum_eq_zero_iff_of_nonneg hq).mp hQ0
      have hp0 : ∀ x ∈ S, p x = 0 := by
        intro x hx
        by_contra hpx
        exact hac x hx hpx (hq0 x hx)
      exact hP0 (Finset.sum_eq_zero hp0)
    have hterm : ∀ x ∈ S,
        p x - (P / Q) * q x ≤ p x * Real.log (p x / q x) - p x * Real.log (P / Q) := by
      intro x hx
      by_cases hpx : p x = 0
      · rw [hpx, zero_mul, zero_mul, sub_self, zero_sub]
        have : 0 ≤ (P / Q) * q x := mul_nonneg (div_nonneg hP_pos.le hQ_pos.le) (hq x hx)
        linarith
      · have hpx_pos : 0 < p x := lt_of_le_of_ne (hp x hx) (Ne.symm hpx)
        have hqx_pos : 0 < q x := lt_of_le_of_ne (hq x hx) (Ne.symm (hac x hx hpx))
        have hratio_pos : 0 < (q x / Q) / (p x / P) :=
          div_pos (div_pos hqx_pos hQ_pos) (div_pos hpx_pos hP_pos)
        have hlog := Real.log_le_sub_one_of_pos hratio_pos
        have hlog_eq :
            Real.log ((q x / Q) / (p x / P)) =
              Real.log (P / Q) - Real.log (p x / q x) := by
          rw [Real.log_div (div_pos hqx_pos hQ_pos).ne' (div_pos hpx_pos hP_pos).ne',
              Real.log_div hqx_pos.ne' hQ_pos.ne',
              Real.log_div hpx_pos.ne' hP_pos.ne',
              Real.log_div hP_pos.ne' hQ_pos.ne',
              Real.log_div hpx_pos.ne' hqx_pos.ne']
          ring
        rw [hlog_eq] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hpx_pos.le
        have hsimp : p x * ((q x / Q) / (p x / P) - 1) = (P / Q) * q x - p x := by
          field_simp [hpx_pos.ne', hP_pos.ne', hQ_pos.ne']
          ring
        linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
    have hcancel : P - P / Q * Q = 0 := by field_simp [hQ_pos.ne']
    linarith

/-- Gibbs' inequality: `D_KL(p ‖ q) ≥ 0`. -/
lemma kl_nonneg {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProb p) (hq : IsProb q) (hac : AbsCont p q) :
    0 ≤ kl p q := by
  have h := log_sum_ineq (S := Finset.univ)
    (fun x _ => hp.nonneg x) (fun x _ => hq.nonneg x) (fun x _ => hac x)
  rw [hp.sum_eq_one, hq.sum_eq_one, div_one, Real.log_one, mul_zero] at h
  exact h

/-- Uniform-distribution KL identity (starting point of `optimal.md`, Theorem 4):
    if `μ` is uniform on a nonempty `S : Finset α`, then
    `D_KL(μ ‖ Q) = E_μ[-log Q(X)] - log |S|`. -/
lemma kl_uniform_eq {α : Type*} [Fintype α] [DecidableEq α] {S : Finset α}
    (hS : S.Nonempty) {Q : α → ℝ} (hQ : ∀ x ∈ S, 0 < Q x) :
    let μ : α → ℝ := fun x => if x ∈ S then (1 : ℝ) / S.card else 0
    kl μ Q = (∑ x : α, μ x * (-Real.log (Q x))) - Real.log (S.card : ℝ) := by
  intro μ
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hμ_sum : ∑ x : α, μ x = 1 := by
    change ∑ x : α, (if x ∈ S then (1 : ℝ) / S.card else 0) = 1
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard_pos.ne']
  unfold kl
  have hterm : ∀ x : α,
      μ x * Real.log (μ x / Q x) =
        μ x * (-Real.log (Q x)) - μ x * Real.log (S.card : ℝ) := by
    intro x
    by_cases hx : x ∈ S
    · have hμx : μ x = (1 : ℝ) / S.card := if_pos hx
      have hQx : 0 < Q x := hQ x hx
      rw [hμx, Real.log_div (div_pos one_pos hcard_pos).ne' hQx.ne',
          Real.log_div one_ne_zero hcard_pos.ne', Real.log_one]
      ring
    · have hμx : μ x = 0 := if_neg hx
      rw [hμx]
      ring
  calc
    ∑ x : α, μ x * Real.log (μ x / Q x)
      = ∑ x : α, (μ x * (-Real.log (Q x)) - μ x * Real.log (S.card : ℝ)) :=
          Finset.sum_congr rfl (fun x _ => hterm x)
    _ = (∑ x : α, μ x * (-Real.log (Q x))) - (∑ x : α, μ x) * Real.log (S.card : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_mul]
    _ = (∑ x : α, μ x * (-Real.log (Q x))) - Real.log (S.card : ℝ) := by
          rw [hμ_sum, one_mul]

/-! ## 2. Pinsker's inequality (proved from scratch) -/

/-- Auxiliary zero-boundary case of binary Pinsker: `2 b² ≤ -log(1 - b)` for `b ∈ [0, 1)`. -/
lemma binary_pinsker_zero {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    2 * b ^ 2 ≤ -Real.log (1 - b) := by
  by_cases hbe : b = 0
  · rw [hbe]; simp
  · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbe)
    let g : ℝ → ℝ := fun x => -Real.log (1 - x) - 2 * x ^ 2
    let dg : ℝ → ℝ := fun x => 1 / (1 - x) - 4 * x
    have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) b, HasDerivAt g (dg x) x := by
      intro x hx
      have h1x : 1 - x ≠ 0 := by linarith [hx.2]
      have hd1 : HasDerivAt (fun t => 1 - t) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      have hd_log : HasDerivAt (fun t => -Real.log (1 - t)) (1 / (1 - x)) x := by
        have := ((Real.hasDerivAt_log h1x).comp x hd1).neg
        convert this using 1
        field_simp [h1x]
      have hd_sq : HasDerivAt (fun t => 2 * t ^ 2) (4 * x) x := by
        have := (hasDerivAt_pow 2 x).const_mul (2 : ℝ)
        convert this using 1
        ring
      exact hd_log.sub hd_sq
    have hg_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) b, 0 ≤ g x :=
      image_le_of_deriv_right_le_deriv_boundary
        (f := fun _ => (0 : ℝ)) (f' := fun _ => (0 : ℝ))
        (B := g) (B' := dg) (a := 0) (b := b)
        continuousOn_const
        (fun x _ => (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt)
        (by simp [g])
        (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hderiv x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt)
        (fun x hx => by
          have hx1 : 0 < 1 - x := by linarith [hx.2]
          dsimp [dg]
          have hrew : 1 / (1 - x) - 4 * x = (1 - 2 * x) ^ 2 / (1 - x) := by
            field_simp [hx1.ne']
            ring
          rw [hrew]
          exact div_nonneg (sq_nonneg _) hx1.le)
    have hgb : 0 ≤ g b := hg_nonneg b ⟨hb0, le_rfl⟩
    dsimp [g] at hgb
    linarith

/-- Binary Pinsker inequality:
    `2 (a - b)² ≤ a log(a / b) + (1 - a) log((1 - a) / (1 - b))`. -/
lemma binary_pinsker {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hac0 : a ≠ 0 → b ≠ 0) (hac1 : 1 - a ≠ 0 → 1 - b ≠ 0) :
    2 * (a - b) ^ 2 ≤ a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) := by
  by_cases ha_zero : a = 0
  · subst ha_zero
    have hb_lt1 : b < 1 := lt_of_le_of_ne hb1 (by
      intro h; exact hac1 (by norm_num) (by linarith))
    have h := binary_pinsker_zero hb0 hb_lt1
    have hlog : Real.log (1 / (1 - b)) = -Real.log (1 - b) := by
      rw [one_div, Real.log_inv]
    simp only [zero_mul, zero_add, sub_zero, one_mul, zero_sub, neg_sq]
    rw [hlog]
    exact h
  · by_cases ha_one : a = 1
    · subst ha_one
      have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm (hac0 one_ne_zero))
      have h := binary_pinsker_zero (b := 1 - b) (by linarith) (by linarith)
      have h1 : 1 - (1 - b) = b := by ring
      rw [h1] at h
      have hlog : Real.log (1 / b) = -Real.log b := by rw [one_div, Real.log_inv]
      simp only [one_mul, sub_self, zero_mul, add_zero]
      rw [hlog]
      exact h
    · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_zero)
      have ha_lt1 : a < 1 := lt_of_le_of_ne ha1 ha_one
      have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm (hac0 ha_zero))
      have hb_lt1 : b < 1 := lt_of_le_of_ne hb1 (by
        intro h; exact hac1 (by linarith) (by linarith))
      let g : ℝ → ℝ := fun x =>
        a * Real.log (a / x) + (1 - a) * Real.log ((1 - a) / (1 - x)) - 2 * (a - x) ^ 2
      let dg : ℝ → ℝ := fun x => (x - a) * (1 / (x * (1 - x)) - 4)
      have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (dg x) x := by
        intro x hx
        have hx0 : x ≠ 0 := hx.1.ne'
        have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
        have hd_t1 : HasDerivAt (fun t => a * Real.log (a / t)) (-a / x) x := by
          have hd_eq : (fun t => a * Real.log (a / t)) =ᶠ[nhds x]
              (fun t => a * Real.log a - a * Real.log t) := by
            filter_upwards [eventually_ne_nhds hx0] with t ht
            rw [Real.log_div ha_pos.ne' ht]; ring
          have hd' : HasDerivAt (fun t => a * Real.log a - a * Real.log t) (-(a * x⁻¹)) x := by
            simpa using (hasDerivAt_const x (a * Real.log a)).sub
              ((Real.hasDerivAt_log hx0).const_mul a)
          exact (hd'.congr_of_eventuallyEq hd_eq).congr_deriv (by field_simp [hx0])
        have hd_t2 : HasDerivAt (fun t => (1 - a) * Real.log ((1 - a) / (1 - t)))
            ((1 - a) / (1 - x)) x := by
          have hd_eq : (fun t => (1 - a) * Real.log ((1 - a) / (1 - t))) =ᶠ[nhds x]
              (fun t => (1 - a) * Real.log (1 - a) - (1 - a) * Real.log (1 - t)) := by
            have hne : ∀ᶠ t in nhds x, 1 - t ≠ 0 :=
              (continuous_const.sub continuous_id).continuousAt.eventually_ne hx1
            filter_upwards [hne] with t ht
            rw [Real.log_div (sub_pos.mpr ha_lt1).ne' ht]; ring
          have hd1 : HasDerivAt (fun t => 1 - t) (-1) x := by
            simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
          have hd_log : HasDerivAt (fun t => Real.log (1 - t)) (-(1 - x)⁻¹) x := by
            simpa [mul_neg_one] using (Real.hasDerivAt_log hx1).comp x hd1
          have hd' : HasDerivAt
              (fun t => (1 - a) * Real.log (1 - a) - (1 - a) * Real.log (1 - t))
              (-((1 - a) * -(1 - x)⁻¹)) x := by
            simpa using (hasDerivAt_const x ((1 - a) * Real.log (1 - a))).sub
              (hd_log.const_mul (1 - a))
          exact (hd'.congr_of_eventuallyEq hd_eq).congr_deriv (by field_simp [hx1])
        have hd_t3 : HasDerivAt (fun t => 2 * (a - t) ^ 2) (-4 * (a - x)) x := by
          have hd_sub : HasDerivAt (fun t => a - t) (-1) x := by
            simpa using (hasDerivAt_const x a).sub (hasDerivAt_id x)
          have := ((hasDerivAt_pow 2 (a - x)).comp x hd_sub).const_mul (2 : ℝ)
          convert this using 1
          ring
        have hsum := (hd_t1.add hd_t2).sub hd_t3
        exact hsum.congr_deriv (by dsimp [dg]; field_simp [hx0, hx1]; ring)
      have hfactor_nonneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ 1 / (x * (1 - x)) - 4 := by
        intro x hx
        have hden : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
        have hrew : 1 / (x * (1 - x)) - 4 = (1 - 2 * x) ^ 2 / (x * (1 - x)) := by
          field_simp [hden.ne']; ring
        rw [hrew]
        exact div_nonneg (sq_nonneg _) hden.le
      have hga : g a = 0 := by
        dsimp [g]
        rw [div_self ha_pos.ne', div_self (sub_pos.mpr ha_lt1).ne', Real.log_one]
        ring
      have hgb : 0 ≤ g b := by
        rcases lt_trichotomy b a with hba | rfl | hab
        · have hsub : Set.Icc b a ⊆ Set.Ioo 0 1 := fun x hx =>
            ⟨lt_of_lt_of_le hb_pos hx.1, lt_of_le_of_lt hx.2 ha_lt1⟩
          have hle : ∀ x ∈ Set.Icc b a, g x ≤ g b :=
            image_le_of_deriv_right_le_deriv_boundary
              (f := g) (f' := dg)
              (B := fun _ => g b) (B' := fun _ => (0 : ℝ)) (a := b) (b := a)
              (fun x hx => (hderiv x (hsub hx)).continuousAt.continuousWithinAt)
              (fun x hx => (hderiv x (hsub (Set.Ico_subset_Icc_self hx))).hasDerivWithinAt)
              (le_refl _)
              continuousOn_const
              (fun x _ => (hasDerivAt_const x (g b)).hasDerivWithinAt)
              (fun x hx => by
                dsimp [dg]
                exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2.le)
                  (hfactor_nonneg x (hsub (Set.Ico_subset_Icc_self hx))))
          have := hle a ⟨hba.le, le_rfl⟩
          linarith
        · linarith
        · have hsub : Set.Icc a b ⊆ Set.Ioo 0 1 := fun x hx =>
            ⟨lt_of_lt_of_le ha_pos hx.1, lt_of_le_of_lt hx.2 hb_lt1⟩
          have hge : ∀ x ∈ Set.Icc a b, 0 ≤ g x :=
            image_le_of_deriv_right_le_deriv_boundary
              (f := fun _ => (0 : ℝ)) (f' := fun _ => (0 : ℝ))
              (B := g) (B' := dg) (a := a) (b := b)
              continuousOn_const
              (fun x _ => (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt)
              (by dsimp; linarith)
              (fun x hx => (hderiv x (hsub hx)).continuousAt.continuousWithinAt)
              (fun x hx => (hderiv x (hsub (Set.Ico_subset_Icc_self hx))).hasDerivWithinAt)
              (fun x hx => by
                dsimp [dg]
                exact mul_nonneg (sub_nonneg.mpr hx.1)
                  (hfactor_nonneg x (hsub (Set.Ico_subset_Icc_self hx))))
          exact hge b ⟨hab.le, le_rfl⟩
      dsimp [g] at hgb
      linarith

/-- Pinsker's inequality (squared form): `2 * TV(p, q)² ≤ D_KL(p ‖ q)`. -/
theorem pinsker_sq {α : Type*} [Fintype α] [DecidableEq α] {p q : α → ℝ}
    (hp : IsProb p) (hq : IsProb q) (hac : AbsCont p q) :
    2 * (tv p q) ^ 2 ≤ kl p q := by
  classical
  set A : Finset α := Finset.univ.filter (fun x => q x ≤ p x)
  set a : ℝ := ∑ x ∈ A, p x
  set b : ℝ := ∑ x ∈ A, q x
  have ha0 : 0 ≤ a := Finset.sum_nonneg (fun x _ => hp.nonneg x)
  have hb0 : 0 ≤ b := Finset.sum_nonneg (fun x _ => hq.nonneg x)
  have ha_compl : ∑ x ∈ Aᶜ, p x = 1 - a := by
    have := Finset.sum_add_sum_compl A p
    rw [hp.sum_eq_one] at this
    linarith
  have hb_compl : ∑ x ∈ Aᶜ, q x = 1 - b := by
    have := Finset.sum_add_sum_compl A q
    rw [hq.sum_eq_one] at this
    linarith
  have ha1 : a ≤ 1 := by
    have : 0 ≤ ∑ x ∈ Aᶜ, p x := Finset.sum_nonneg (fun x _ => hp.nonneg x)
    linarith
  have hb1 : b ≤ 1 := by
    have : 0 ≤ ∑ x ∈ Aᶜ, q x := Finset.sum_nonneg (fun x _ => hq.nonneg x)
    linarith
  have hac0 : a ≠ 0 → b ≠ 0 := by
    intro ha hb
    apply ha
    have hq0 : ∀ x ∈ A, q x = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hq.nonneg x)).mp hb
    exact Finset.sum_eq_zero (fun x hx => by by_contra hpx; exact hac x hpx (hq0 x hx))
  have hac1 : 1 - a ≠ 0 → 1 - b ≠ 0 := by
    rw [← ha_compl, ← hb_compl]
    intro ha hb
    apply ha
    have hq0 : ∀ x ∈ Aᶜ, q x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hq.nonneg x)).mp hb
    exact Finset.sum_eq_zero (fun x hx => by by_contra hpx; exact hac x hpx (hq0 x hx))
  have htv : tv p q = a - b := tv_eq_event_diff hp hq
  have hbin := binary_pinsker ha0 ha1 hb0 hb1 hac0 hac1
  have hls1 := log_sum_ineq (S := A)
    (fun x _ => hp.nonneg x) (fun x _ => hq.nonneg x) (fun x _ => hac x)
  have hls2 := log_sum_ineq (S := Aᶜ)
    (fun x _ => hp.nonneg x) (fun x _ => hq.nonneg x) (fun x _ => hac x)
  rw [ha_compl, hb_compl] at hls2
  have hkl_split : kl p q =
      (∑ x ∈ A, p x * Real.log (p x / q x)) + (∑ x ∈ Aᶜ, p x * Real.log (p x / q x)) :=
    (Finset.sum_add_sum_compl A (fun x => p x * Real.log (p x / q x))).symm
  rw [htv, hkl_split]
  linarith

/-- Pinsker's inequality: `TV(p, q) ≤ √(D_KL(p ‖ q) / 2)`. -/
theorem pinsker {α : Type*} [Fintype α] [DecidableEq α] {p q : α → ℝ}
    (hp : IsProb p) (hq : IsProb q) (hac : AbsCont p q) :
    tv p q ≤ Real.sqrt (kl p q / 2) := by
  have hsq := pinsker_sq hp hq hac
  have htv_nonneg : 0 ≤ tv p q := tv_nonneg p q
  have hle : (tv p q) ^ 2 ≤ kl p q / 2 := by linarith
  calc
    tv p q = Real.sqrt ((tv p q) ^ 2) := (Real.sqrt_sq htv_nonneg).symm
    _ ≤ Real.sqrt (kl p q / 2) := Real.sqrt_le_sqrt hle

/-! ## 3. Finite Jensen's inequality for `Real.sqrt` -/

/-- Weighted Jensen's inequality for `Real.sqrt` via Cauchy-Schwarz. -/
lemma jensen_sqrt_weighted {ι : Type*} (S : Finset ι) {w x : ι → ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hw_sum : ∑ i ∈ S, w i = 1) (hx : ∀ i ∈ S, 0 ≤ x i) :
    ∑ i ∈ S, w i * Real.sqrt (x i) ≤ Real.sqrt (∑ i ∈ S, w i * x i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i * x i))
  have hlhs : ∑ i ∈ S, Real.sqrt (w i) * Real.sqrt (w i * x i) =
      ∑ i ∈ S, w i * Real.sqrt (x i) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Real.sqrt_mul (hw i hi), ← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have hrhs1 : ∑ i ∈ S, (Real.sqrt (w i)) ^ 2 = 1 := by
    rw [← hw_sum]
    exact Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hw i hi))
  have hrhs2 : ∑ i ∈ S, (Real.sqrt (w i * x i)) ^ 2 = ∑ i ∈ S, w i * x i :=
    Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (mul_nonneg (hw i hi) (hx i hi)))
  rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
  have hsum_nonneg : 0 ≤ ∑ i ∈ S, w i * Real.sqrt (x i) :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (Real.sqrt_nonneg _))
  calc
    ∑ i ∈ S, w i * Real.sqrt (x i)
      = Real.sqrt ((∑ i ∈ S, w i * Real.sqrt (x i)) ^ 2) := (Real.sqrt_sq hsum_nonneg).symm
    _ ≤ Real.sqrt (∑ i ∈ S, w i * x i) := Real.sqrt_le_sqrt hcs

/-- Uniform Jensen's inequality for `Real.sqrt` on a nonempty finite set. -/
lemma jensen_sqrt_avg {ι : Type*} {S : Finset ι} (hS : S.Nonempty) {x : ι → ℝ}
    (hx : ∀ i ∈ S, 0 ≤ x i) :
    (∑ i ∈ S, Real.sqrt (x i)) / (S.card : ℝ) ≤
      Real.sqrt ((∑ i ∈ S, x i) / (S.card : ℝ)) := by
  have hc : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have h := jensen_sqrt_weighted S (w := fun _ => (1 : ℝ) / S.card) (x := x)
    (fun _ _ => div_nonneg zero_le_one hc.le)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hc.ne'])
    hx
  have hlhs : ∑ i ∈ S, (1 : ℝ) / S.card * Real.sqrt (x i) =
      (∑ i ∈ S, Real.sqrt (x i)) / S.card := by
    rw [← Finset.mul_sum]; ring
  have hrhs : ∑ i ∈ S, (1 : ℝ) / S.card * x i = (∑ i ∈ S, x i) / S.card := by
    rw [← Finset.mul_sum]; ring
  rw [hlhs, hrhs] at h
  exact h

/-! ## 4. Finite path distributions, conditionals, and KL chain rule -/

section PathChainRule

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Prefix of length `k` of a path of length `m` (`k ≤ m`). -/
def prefixOf {m k : ℕ} (hk : k ≤ m) (x : Fin m → A) : Fin k → A :=
  fun t => x ⟨t.1, Nat.lt_of_lt_of_le t.2 hk⟩

/-- Prefix marginal distribution on `Fin k → A`. -/
def prefixDist {m k : ℕ} (μ : (Fin m → A) → ℝ) (hk : k ≤ m) : (Fin k → A) → ℝ :=
  pushforward (prefixOf hk) μ

omit [Fintype A] [DecidableEq A] in
lemma prefixOf_trans {m k l : ℕ} (hlk : l ≤ k) (hkm : k ≤ m) (x : Fin m → A) :
    prefixOf hlk (prefixOf hkm x) = prefixOf (le_trans hlk hkm) x :=
  rfl

lemma prefixDist_trans {m k l : ℕ} (μ : (Fin m → A) → ℝ) (hlk : l ≤ k) (hkm : k ≤ m) :
    prefixDist (prefixDist μ hkm) hlk = prefixDist μ (le_trans hlk hkm) := by
  funext u
  unfold prefixDist pushforward
  calc
    ∑ v ∈ Finset.univ.filter (fun v => prefixOf hlk v = u),
        ∑ x ∈ Finset.univ.filter (fun x => prefixOf hkm x = v), μ x
      = ∑ x ∈ (Finset.univ.filter (fun v => prefixOf hlk v = u)).biUnion
          (fun v => Finset.univ.filter (fun x => prefixOf hkm x = v)), μ x := by
          symm
          apply Finset.sum_biUnion
          intro v1 _ v2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have h1 := (Finset.mem_filter.mp hx1).2
          have h2 := (Finset.mem_filter.mp hx2).2
          exact hne (h1.symm.trans h2)
    _ = ∑ x ∈ Finset.univ.filter (fun x => prefixOf (le_trans hlk hkm) x = u), μ x := by
          congr 1
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨v, hvu, hxv⟩
            rw [← hvu, ← hxv]; rfl
          · intro hxu
            exact ⟨prefixOf hkm x, hxu, rfl⟩

lemma prefixDist_self {m : ℕ} (μ : (Fin m → A) → ℝ) :
    prefixDist μ (le_refl m) = μ := by
  funext x
  unfold prefixDist pushforward prefixOf
  have hfilt : Finset.univ.filter (fun y : Fin m → A => (fun t : Fin m => y ⟨t.1, t.2⟩) = x) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  simp only [hfilt, Finset.sum_singleton]

/-- Equivalence splitting `Fin (a + L) → A` into a prefix `Fin a → A` and suffix `Fin L → A`. -/
def splitEquiv (a L : ℕ) : (Fin (a + L) → A) ≃ (Fin a → A) × (Fin L → A) where
  toFun z := (fun t => z (Fin.castAdd L t), fun t => z (Fin.natAdd a t))
  invFun p := Fin.append p.1 p.2
  left_inv z := by
    funext t
    refine Fin.addCases (fun i => ?_) (fun j => ?_) t
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv p := by
    ext t
    · simp [Fin.append_left]
    · simp [Fin.append_right]

/-- Equivalence splitting `Fin (j + 1) → A` into `Fin j → A` and the last letter `A`. -/
def snocEquiv (j : ℕ) : (Fin (j + 1) → A) ≃ (Fin j → A) × A where
  toFun z := (fun t => z t.castSucc, z (Fin.last j))
  invFun p := Fin.snoc p.1 p.2
  left_inv z := by
    funext t
    refine Fin.lastCases ?_ (fun i => ?_) t
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc]
  right_inv p := by
    ext t
    · simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last]

lemma sum_prefixDist_append {m a L : ℕ} (μ : (Fin m → A) → ℝ) (h : a + L ≤ m) (u : Fin a → A) :
    ∑ w : Fin L → A, prefixDist μ h (Fin.append u w) =
      prefixDist μ (le_trans (Nat.le_add_right a L) h) u := by
  rw [← prefixDist_trans μ (Nat.le_add_right a L) h]
  unfold prefixDist pushforward
  let e : (Fin L → A) ≃ {z : Fin (a + L) → A // prefixOf (Nat.le_add_right a L) z = u} :=
    { toFun := fun w => ⟨Fin.append u w, by funext t; exact Fin.append_left u w t⟩
      invFun := fun z => fun t => z.1 (Fin.natAdd a t)
      left_inv := fun w => by funext t; exact Fin.append_right u w t
      right_inv := fun z => by
        ext t
        dsimp only
        refine Fin.addCases (fun i => ?_) (fun j => ?_) t
        · rw [Fin.append_left]
          exact (congrFun z.2 i).symm
        · rw [Fin.append_right] }
  calc
    ∑ w : Fin L → A, ∑ x ∈ Finset.univ.filter (fun x => prefixOf h x = Fin.append u w), μ x
      = ∑ z : {z : Fin (a + L) → A // prefixOf (Nat.le_add_right a L) z = u},
          ∑ x ∈ Finset.univ.filter (fun x => prefixOf h x = z.1), μ x :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ z ∈ Finset.univ.filter (fun z : Fin (a + L) → A =>
            prefixOf (Nat.le_add_right a L) z = u),
          ∑ x ∈ Finset.univ.filter (fun x => prefixOf h x = z), μ x := by
          exact (Finset.sum_subtype
            (p := fun z : Fin (a + L) → A => prefixOf (Nat.le_add_right a L) z = u)
            (Finset.univ.filter (fun z : Fin (a + L) → A => prefixOf (Nat.le_add_right a L) z = u))
            (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
            (fun z => ∑ x ∈ Finset.univ.filter (fun x => prefixOf h x = z), μ x)).symm

lemma sum_prefixDist_snoc {m j : ℕ} (μ : (Fin m → A) → ℝ) (hj : j + 1 ≤ m) (u : Fin j → A) :
    ∑ a : A, prefixDist μ hj (Fin.snoc u a) =
      prefixDist μ (le_trans (Nat.le_succ j) hj) u := by
  rw [← prefixDist_trans μ (Nat.le_succ j) hj]
  unfold prefixDist pushforward
  let e : A ≃ {z : Fin (j + 1) → A // prefixOf (Nat.le_succ j) z = u} :=
    { toFun := fun a => ⟨Fin.snoc u a, by
        funext t
        have ht : (⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.le_succ j)⟩ : Fin (j + 1)) = t.castSucc := rfl
        dsimp only [prefixOf]
        rw [ht, Fin.snoc_castSucc]⟩
      invFun := fun z => z.1 (Fin.last j)
      left_inv := fun a => by simp [Fin.snoc_last]
      right_inv := fun z => by
        ext t
        dsimp only
        refine Fin.lastCases ?_ (fun i => ?_) t
        · exact Fin.snoc_last _ _
        · rw [Fin.snoc_castSucc]
          exact (congrFun z.2 i).symm }
  calc
    ∑ a : A, ∑ x ∈ Finset.univ.filter (fun x => prefixOf hj x = Fin.snoc u a), μ x
      = ∑ z : {z : Fin (j + 1) → A // prefixOf (Nat.le_succ j) z = u},
          ∑ x ∈ Finset.univ.filter (fun x => prefixOf hj x = z.1), μ x :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ z ∈ Finset.univ.filter (fun z : Fin (j + 1) → A =>
            prefixOf (Nat.le_succ j) z = u),
          ∑ x ∈ Finset.univ.filter (fun x => prefixOf hj x = z), μ x := by
          exact (Finset.sum_subtype
            (p := fun z : Fin (j + 1) → A => prefixOf (Nat.le_succ j) z = u)
            (Finset.univ.filter (fun z : Fin (j + 1) → A => prefixOf (Nat.le_succ j) z = u))
            (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
            (fun z => ∑ x ∈ Finset.univ.filter (fun x => prefixOf hj x = z), μ x)).symm

/-- Conditional distribution of letter `j` given prefix `u : Fin j → A`. -/
noncomputable def condStep {m : ℕ} (μ : (Fin m → A) → ℝ) {j : ℕ} (hj : j + 1 ≤ m)
    (u : Fin j → A) (a : A) : ℝ :=
  prefixDist μ hj (Fin.snoc u a) / prefixDist μ (le_trans (Nat.le_succ j) hj) u

/-- Conditional distribution of the `L`-step block `[a, a + L)` given prefix `u : Fin a → A`. -/
noncomputable def condBlock {m : ℕ} (μ : (Fin m → A) → ℝ) {a L : ℕ} (h : a + L ≤ m)
    (u : Fin a → A) (w : Fin L → A) : ℝ :=
  prefixDist μ h (Fin.append u w) / prefixDist μ (le_trans (Nat.le_add_right a L) h) u

lemma isProb_condStep {m : ℕ} {μ : (Fin m → A) → ℝ} (hμ : IsProb μ)
    {j : ℕ} (hj : j + 1 ≤ m) {u : Fin j → A}
    (hu : 0 < prefixDist μ (le_trans (Nat.le_succ j) hj) u) :
    IsProb (condStep μ hj u) where
  nonneg a := div_nonneg (pushforward_nonneg _ hμ.nonneg _) hu.le
  sum_eq_one := by
    unfold condStep
    rw [← Finset.sum_div, sum_prefixDist_snoc, div_self hu.ne']

lemma isProb_condBlock {m : ℕ} {μ : (Fin m → A) → ℝ} (hμ : IsProb μ)
    {a L : ℕ} (h : a + L ≤ m) {u : Fin a → A}
    (hu : 0 < prefixDist μ (le_trans (Nat.le_add_right a L) h) u) :
    IsProb (condBlock μ h u) where
  nonneg w := div_nonneg (pushforward_nonneg _ hμ.nonneg _) hu.le
  sum_eq_one := by
    unfold condBlock
    rw [← Finset.sum_div, sum_prefixDist_append, div_self hu.ne']

lemma absCont_condBlock {m : ℕ} {μ Q : (Fin m → A) → ℝ}
    (hQ : IsProb Q) (hac : AbsCont μ Q)
    {a L : ℕ} (h : a + L ≤ m) {u : Fin a → A}
    (hu : 0 < prefixDist μ (le_trans (Nat.le_add_right a L) h) u) :
    AbsCont (condBlock μ h u) (condBlock Q h u) := by
  have hac_aL : AbsCont (prefixDist μ h) (prefixDist Q h) :=
    hac.pushforward _ hQ.nonneg
  have hac_a : AbsCont (prefixDist μ (le_trans (Nat.le_add_right a L) h))
      (prefixDist Q (le_trans (Nat.le_add_right a L) h)) :=
    hac.pushforward _ hQ.nonneg
  have hQu : 0 < prefixDist Q (le_trans (Nat.le_add_right a L) h) u :=
    hac_a.pos_of_pos (pushforward_nonneg _ hQ.nonneg) hu
  intro w hw
  unfold condBlock at hw ⊢
  have hnum : prefixDist μ h (Fin.append u w) ≠ 0 := by
    intro h0; rw [h0, zero_div] at hw; exact hw rfl
  exact div_ne_zero (hac_aL _ hnum) hQu.ne'

/-- Expected conditional KL at step `j` (0-indexed, `j < m`). Returns `0` if `j ≥ m`. -/
noncomputable def stepKL {m : ℕ} (μ Q : (Fin m → A) → ℝ) (j : ℕ) : ℝ :=
  if hj : j + 1 ≤ m then
    ∑ u : Fin j → A,
      prefixDist μ (le_trans (Nat.le_succ j) hj) u *
        kl (condStep μ hj u) (condStep Q hj u)
  else 0

lemma stepKL_nonneg {m : ℕ} {μ Q : (Fin m → A) → ℝ}
    (hμ : IsProb μ) (hQ : IsProb Q) (hac : AbsCont μ Q) (j : ℕ) :
    0 ≤ stepKL μ Q j := by
  unfold stepKL
  split_ifs with hj
  · apply Finset.sum_nonneg
    intro u _
    have hμu_nonneg : 0 ≤ prefixDist μ (le_trans (Nat.le_succ j) hj) u :=
      pushforward_nonneg _ hμ.nonneg u
    by_cases hμu0 : prefixDist μ (le_trans (Nat.le_succ j) hj) u = 0
    · rw [hμu0, zero_mul]
    · have hμu_pos : 0 < prefixDist μ (le_trans (Nat.le_succ j) hj) u :=
        lt_of_le_of_ne hμu_nonneg (Ne.symm hμu0)
      have hac_j : AbsCont (prefixDist μ (le_trans (Nat.le_succ j) hj))
          (prefixDist Q (le_trans (Nat.le_succ j) hj)) :=
        hac.pushforward _ hQ.nonneg
      have hQu_pos : 0 < prefixDist Q (le_trans (Nat.le_succ j) hj) u :=
        hac_j.pos_of_pos (pushforward_nonneg _ hQ.nonneg) hμu_pos
      have hac_step : AbsCont (condStep μ hj u) (condStep Q hj u) := by
        have hac_succ := hac.pushforward (prefixOf hj) hQ.nonneg
        intro a ha
        unfold condStep at ha ⊢
        have hnum : prefixDist μ hj (Fin.snoc u a) ≠ 0 := by
          intro h0; rw [h0, zero_div] at ha; exact ha rfl
        exact div_ne_zero (hac_succ _ hnum) hQu_pos.ne'
      exact mul_nonneg hμu_pos.le
        (kl_nonneg (isProb_condStep hμ hj hμu_pos) (isProb_condStep hQ hj hQu_pos) hac_step)
  · exact le_refl 0

/-- Block KL chain rule:
    `D_KL(P_{a+L} ‖ Q_{a+L}) = D_KL(P_a ‖ Q_a) + E_{u ~ P_a}[D_KL(μ_block(a, L | u) ‖ Q_block(a, L | u))]`. -/
theorem kl_prefix_add {m a L : ℕ} {μ Q : (Fin m → A) → ℝ}
    (hμ : IsProb μ) (hQ : IsProb Q) (hac : AbsCont μ Q) (h : a + L ≤ m) :
    kl (prefixDist μ h) (prefixDist Q h) =
      kl (prefixDist μ (le_trans (Nat.le_add_right a L) h))
         (prefixDist Q (le_trans (Nat.le_add_right a L) h)) +
      ∑ u : Fin a → A,
        prefixDist μ (le_trans (Nat.le_add_right a L) h) u *
          kl (condBlock μ h u) (condBlock Q h u) := by
  set ha := le_trans (Nat.le_add_right a L) h
  have hac_aL : AbsCont (prefixDist μ h) (prefixDist Q h) :=
    hac.pushforward _ hQ.nonneg
  have hac_a : AbsCont (prefixDist μ ha) (prefixDist Q ha) :=
    hac.pushforward _ hQ.nonneg
  unfold kl
  rw [Fintype.sum_equiv (splitEquiv a L) _
    (fun p : (Fin a → A) × (Fin L → A) =>
      prefixDist μ h (Fin.append p.1 p.2) *
        Real.log (prefixDist μ h (Fin.append p.1 p.2) /
          prefixDist Q h (Fin.append p.1 p.2)))
    (fun z => by
      dsimp only
      have hz : Fin.append (splitEquiv a L z).1 (splitEquiv a L z).2 = z :=
        (splitEquiv a L).left_inv z
      rw [hz])]
  rw [Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  by_cases hμu0 : prefixDist μ ha u = 0
  · have hμuw0 : ∀ w : Fin L → A, prefixDist μ h (Fin.append u w) = 0 := by
      have hsum := sum_prefixDist_append μ h u
      rw [hμu0] at hsum
      exact fun w => (Finset.sum_eq_zero_iff_of_nonneg
        (fun w' _ => pushforward_nonneg _ hμ.nonneg _)).mp hsum w (Finset.mem_univ w)
    rw [hμu0, zero_mul, zero_mul, add_zero]
    exact Finset.sum_eq_zero (fun w _ => by rw [hμuw0 w, zero_mul])
  · have hμu_pos : 0 < prefixDist μ ha u :=
      lt_of_le_of_ne (pushforward_nonneg _ hμ.nonneg u) (Ne.symm hμu0)
    have hQu_pos : 0 < prefixDist Q ha u :=
      hac_a.pos_of_pos (pushforward_nonneg _ hQ.nonneg) hμu_pos
    rw [Finset.mul_sum]
    have hterm : ∀ w : Fin L → A,
        prefixDist μ h (Fin.append u w) *
          Real.log (prefixDist μ h (Fin.append u w) / prefixDist Q h (Fin.append u w)) =
        prefixDist μ h (Fin.append u w) *
          Real.log (prefixDist μ ha u / prefixDist Q ha u) +
        prefixDist μ ha u *
          (condBlock μ h u w * Real.log (condBlock μ h u w / condBlock Q h u w)) := by
      intro w
      by_cases hμw0 : prefixDist μ h (Fin.append u w) = 0
      · simp [condBlock, hμw0]
      · have hμw_pos : 0 < prefixDist μ h (Fin.append u w) :=
          lt_of_le_of_ne (pushforward_nonneg _ hμ.nonneg _) (Ne.symm hμw0)
        have hQw_pos : 0 < prefixDist Q h (Fin.append u w) :=
          hac_aL.pos_of_pos (pushforward_nonneg _ hQ.nonneg) hμw_pos
        have hratio :
            prefixDist μ h (Fin.append u w) / prefixDist Q h (Fin.append u w) =
            (prefixDist μ ha u / prefixDist Q ha u) *
              (condBlock μ h u w / condBlock Q h u w) := by
          unfold condBlock
          field_simp [hμu_pos.ne', hQu_pos.ne', hQw_pos.ne']
          ring
        have hcb_pos : 0 < condBlock μ h u w / condBlock Q h u w :=
          div_pos (div_pos hμw_pos hμu_pos) (div_pos hQw_pos hQu_pos)
        rw [hratio, Real.log_mul (div_pos hμu_pos hQu_pos).ne' hcb_pos.ne']
        have hmul : prefixDist μ ha u * condBlock μ h u w = prefixDist μ h (Fin.append u w) := by
          unfold condBlock
          exact mul_div_cancel₀ _ hμu_pos.ne'
        rw [← mul_assoc, hmul]
        ring
    calc
      ∑ w : Fin L → A,
          prefixDist μ h (Fin.append u w) *
            Real.log (prefixDist μ h (Fin.append u w) / prefixDist Q h (Fin.append u w))
        = ∑ w : Fin L → A,
            (prefixDist μ h (Fin.append u w) * Real.log (prefixDist μ ha u / prefixDist Q ha u) +
             prefixDist μ ha u *
               (condBlock μ h u w * Real.log (condBlock μ h u w / condBlock Q h u w))) :=
            Finset.sum_congr rfl (fun w _ => hterm w)
      _ = (∑ w : Fin L → A, prefixDist μ h (Fin.append u w)) *
            Real.log (prefixDist μ ha u / prefixDist Q ha u) +
          ∑ w : Fin L → A, prefixDist μ ha u *
            (condBlock μ h u w * Real.log (condBlock μ h u w / condBlock Q h u w)) := by
            rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ = prefixDist μ ha u * Real.log (prefixDist μ ha u / prefixDist Q ha u) +
          ∑ w : Fin L → A, prefixDist μ ha u *
            (condBlock μ h u w * Real.log (condBlock μ h u w / condBlock Q h u w)) := by
            rw [sum_prefixDist_append]

/-- Single-step KL chain rule: `D_KL(P_{j+1} ‖ Q_{j+1}) = D_KL(P_j ‖ Q_j) + e_j(μ, Q)`. -/
theorem kl_prefix_succ {m j : ℕ} {μ Q : (Fin m → A) → ℝ}
    (hμ : IsProb μ) (hQ : IsProb Q) (hac : AbsCont μ Q) (hj : j + 1 ≤ m) :
    kl (prefixDist μ hj) (prefixDist Q hj) =
      kl (prefixDist μ (le_trans (Nat.le_succ j) hj))
         (prefixDist Q (le_trans (Nat.le_succ j) hj)) +
      stepKL μ Q j := by
  have hadd := kl_prefix_add (a := j) (L := 1) hμ hQ hac hj
  rw [hadd]
  congr 1
  unfold stepKL
  rw [dif_pos hj]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  congr 1
  unfold kl
  let e : (Fin 1 → A) ≃ A := Equiv.funUnique (Fin 1) A
  refine Fintype.sum_equiv e _ _ (fun w => ?_)
  have happ : Fin.append u w = Fin.snoc u (w 0) := by
    funext t
    refine Fin.lastCases ?_ (fun i => ?_) t
    · rw [Fin.snoc_last]
      have : Fin.last j = Fin.natAdd j 0 := by ext; simp
      rw [this, Fin.append_right]
    · rw [Fin.snoc_castSucc]
      have : i.castSucc = Fin.castAdd 1 i := by ext; simp
      rw [this, Fin.append_left]
  have hdef : (default : Fin 1) = 0 := rfl
  simp only [condBlock, condStep, e, Equiv.funUnique_apply, happ, hdef]

/-- Prefix of length 0 has KL divergence 0. -/
lemma kl_prefix_zero {m : ℕ} {μ Q : (Fin m → A) → ℝ} (hμ : IsProb μ) (hQ : IsProb Q) :
    kl (prefixDist μ (Nat.zero_le m)) (prefixDist Q (Nat.zero_le m)) = 0 := by
  have h1 : ∀ u : Fin 0 → A, prefixDist μ (Nat.zero_le m) u = 1 := by
    intro u
    have huniq : ∀ v : Fin 0 → A, v = u := fun v => funext (fun t => Fin.elim0 t)
    have hsum := (hμ.pushforward (prefixOf (Nat.zero_le m))).sum_eq_one
    rw [Fintype.sum_unique] at hsum
    have : default = u := huniq default
    rwa [this] at hsum
  have h2 : ∀ u : Fin 0 → A, prefixDist Q (Nat.zero_le m) u = 1 := by
    intro u
    have huniq : ∀ v : Fin 0 → A, v = u := fun v => funext (fun t => Fin.elim0 t)
    have hsum := (hQ.pushforward (prefixOf (Nat.zero_le m))).sum_eq_one
    rw [Fintype.sum_unique] at hsum
    have : default = u := huniq default
    rwa [this] at hsum
  unfold kl
  refine Finset.sum_eq_zero (fun u _ => ?_)
  rw [h1 u, h2 u, div_one, Real.log_one, mul_zero]

/-- Prefix KL chain rule by induction: `D_KL(P_k ‖ Q_k) = ∑_{j < k} e_j(μ, Q)`. -/
theorem kl_prefix_eq_sum {m k : ℕ} {μ Q : (Fin m → A) → ℝ}
    (hμ : IsProb μ) (hQ : IsProb Q) (hac : AbsCont μ Q) (hk : k ≤ m) :
    kl (prefixDist μ hk) (prefixDist Q hk) = ∑ j ∈ Finset.range k, stepKL μ Q j := by
  induction k with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    exact kl_prefix_zero hμ hQ
  | succ k ih =>
    rw [Finset.sum_range_succ, kl_prefix_succ hμ hQ hac hk, ih (le_trans (Nat.le_succ k) hk)]

/-- Full path KL chain rule: `D_KL(μ ‖ Q) = ∑_{j < m} e_j(μ, Q)`. -/
theorem kl_eq_sum_stepKL {m : ℕ} {μ Q : (Fin m → A) → ℝ}
    (hμ : IsProb μ) (hQ : IsProb Q) (hac : AbsCont μ Q) :
    kl μ Q = ∑ j ∈ Finset.range m, stepKL μ Q j := by
  have h := kl_prefix_eq_sum hμ hQ hac (le_refl m)
  rwa [prefixDist_self, prefixDist_self] at h

/-- Expected conditional block KL equals the sum of `stepKL` over `[a, a + L)`. -/
theorem expected_condBlock_kl_eq_sum {m a L : ℕ} {μ Q : (Fin m → A) → ℝ}
    (hμ : IsProb μ) (hQ : IsProb Q) (hac : AbsCont μ Q) (h : a + L ≤ m) :
    ∑ u : Fin a → A,
      prefixDist μ (le_trans (Nat.le_add_right a L) h) u *
        kl (condBlock μ h u) (condBlock Q h u) =
    ∑ j ∈ Finset.Ico a (a + L), stepKL μ Q j := by
  have hadd := kl_prefix_add hμ hQ hac h
  rw [kl_prefix_eq_sum hμ hQ hac h,
      kl_prefix_eq_sum hμ hQ hac (le_trans (Nat.le_add_right a L) h)] at hadd
  have hsplit : ∑ j ∈ Finset.range (a + L), stepKL μ Q j =
      (∑ j ∈ Finset.range a, stepKL μ Q j) + ∑ j ∈ Finset.Ico a (a + L), stepKL μ Q j := by
    have hunion : Finset.range a ∪ Finset.Ico a (a + L) = Finset.range (a + L) := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range a) (Finset.Ico a (a + L)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2
      omega
    rw [← hunion, Finset.sum_union hdisj]
  linarith

/-- Expected conditional block TV bound via Pinsker + Jensen + block KL chain rule. -/
theorem expected_condBlock_tv_le {m a L : ℕ} {μ Q : (Fin m → A) → ℝ}
    (hμ : IsProb μ) (hQ : IsProb Q) (hac : AbsCont μ Q) (h : a + L ≤ m) :
    ∑ u : Fin a → A,
      prefixDist μ (le_trans (Nat.le_add_right a L) h) u *
        tv (condBlock μ h u) (condBlock Q h u) ≤
    Real.sqrt ((∑ j ∈ Finset.Ico a (a + L), stepKL μ Q j) / 2) := by
  set ha := le_trans (Nat.le_add_right a L) h
  have hμa : IsProb (prefixDist μ ha) := hμ.pushforward (prefixOf ha)
  have hQa : IsProb (prefixDist Q ha) := hQ.pushforward (prefixOf ha)
  have hac_a : AbsCont (prefixDist μ ha) (prefixDist Q ha) :=
    hac.pushforward _ hQ.nonneg
  let klTerm : (Fin a → A) → ℝ := fun u =>
    if prefixDist μ ha u = 0 then 0 else kl (condBlock μ h u) (condBlock Q h u) / 2
  have hklTerm_nonneg : ∀ u, 0 ≤ klTerm u := by
    intro u
    dsimp [klTerm]
    split_ifs with h0
    · exact le_refl 0
    · have hμu_pos : 0 < prefixDist μ ha u := lt_of_le_of_ne (hμa.nonneg u) (Ne.symm h0)
      have hQu_pos : 0 < prefixDist Q ha u := hac_a.pos_of_pos hQa.nonneg hμu_pos
      exact div_nonneg
        (kl_nonneg (isProb_condBlock hμ h hμu_pos) (isProb_condBlock hQ h hQu_pos)
          (absCont_condBlock hQ hac h hμu_pos))
        (by norm_num)
  have hpoint : ∑ u : Fin a → A, prefixDist μ ha u * tv (condBlock μ h u) (condBlock Q h u) ≤
      ∑ u : Fin a → A, prefixDist μ ha u * Real.sqrt (klTerm u) := by
    apply Finset.sum_le_sum
    intro u _
    by_cases h0 : prefixDist μ ha u = 0
    · rw [h0, zero_mul, zero_mul]
    · have hμu_pos : 0 < prefixDist μ ha u := lt_of_le_of_ne (hμa.nonneg u) (Ne.symm h0)
      have hQu_pos : 0 < prefixDist Q ha u := hac_a.pos_of_pos hQa.nonneg hμu_pos
      apply mul_le_mul_of_nonneg_left _ hμu_pos.le
      dsimp [klTerm]
      rw [if_neg h0]
      exact pinsker (isProb_condBlock hμ h hμu_pos) (isProb_condBlock hQ h hQu_pos)
        (absCont_condBlock hQ hac h hμu_pos)
  have hjensen := jensen_sqrt_weighted Finset.univ
    (w := prefixDist μ ha) (x := klTerm)
    (fun u _ => hμa.nonneg u) hμa.sum_eq_one (fun u _ => hklTerm_nonneg u)
  have hsum_eq : ∑ u : Fin a → A, prefixDist μ ha u * klTerm u =
      (∑ j ∈ Finset.Ico a (a + L), stepKL μ Q j) / 2 := by
    have hrew : ∑ u : Fin a → A, prefixDist μ ha u * klTerm u =
        (∑ u : Fin a → A, prefixDist μ ha u * kl (condBlock μ h u) (condBlock Q h u)) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      dsimp [klTerm]
      split_ifs with h0
      · rw [h0, zero_mul, zero_mul, zero_div]
      · ring
    rw [hrew, expected_condBlock_kl_eq_sum hμ hQ hac h]
  calc
    ∑ u : Fin a → A, prefixDist μ ha u * tv (condBlock μ h u) (condBlock Q h u)
      ≤ ∑ u : Fin a → A, prefixDist μ ha u * Real.sqrt (klTerm u) := hpoint
    _ ≤ Real.sqrt (∑ u : Fin a → A, prefixDist μ ha u * klTerm u) := hjensen
    _ = Real.sqrt ((∑ j ∈ Finset.Ico a (a + L), stepKL μ Q j) / 2) := by rw [hsum_eq]

/-- Projection of a `(gap + r)`-step block onto its last `r` letters. -/
def lastR (gap r : ℕ) (w : Fin (gap + r) → A) : Fin r → A :=
  fun t => w (Fin.natAdd gap t)

/-- Expected conditional TV bound after projecting the `(gap + r)`-step block to its last `r` letters. -/
theorem expected_condWindow_tv_le {m a gap r : ℕ} {μ Q : (Fin m → A) → ℝ}
    (hμ : IsProb μ) (hQ : IsProb Q) (hac : AbsCont μ Q) (h : a + (gap + r) ≤ m) :
    ∑ u : Fin a → A,
      prefixDist μ (le_trans (Nat.le_add_right a (gap + r)) h) u *
        tv (pushforward (lastR gap r) (condBlock μ h u))
           (pushforward (lastR gap r) (condBlock Q h u)) ≤
    Real.sqrt ((∑ j ∈ Finset.Ico a (a + (gap + r)), stepKL μ Q j) / 2) := by
  calc
    ∑ u : Fin a → A,
        prefixDist μ (le_trans (Nat.le_add_right a (gap + r)) h) u *
          tv (pushforward (lastR gap r) (condBlock μ h u))
             (pushforward (lastR gap r) (condBlock Q h u))
      ≤ ∑ u : Fin a → A,
          prefixDist μ (le_trans (Nat.le_add_right a (gap + r)) h) u *
            tv (condBlock μ h u) (condBlock Q h u) := by
          apply Finset.sum_le_sum
          intro u _
          exact mul_le_mul_of_nonneg_left
            (tv_pushforward_le (lastR gap r) _ _) (pushforward_nonneg _ hμ.nonneg u)
    _ ≤ Real.sqrt ((∑ j ∈ Finset.Ico a (a + (gap + r)), stepKL μ Q j) / 2) :=
          expected_condBlock_tv_le hμ hQ hac h

end PathChainRule

/-! ## 5. Finite Markov reference chain restarted from the past -/

section MarkovChain

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A finite-state time-homogeneous Markov chain given by an initial distribution and
    transition probability table. -/
structure MarkovChain (A : Type*) [Fintype A] where
  init : A → ℝ
  trans : A → A → ℝ
  init_prob : IsProb init
  trans_prob : ∀ x, IsProb (trans x)

/-- Law of a fresh `L`-step trajectory of `mc` restarted from state `start`. -/
def markovRunFrom (mc : MarkovChain A) (start : A) : (L : ℕ) → (Fin L → A) → ℝ
  | 0, _ => 1
  | L + 1, w => mc.trans start (w 0) * markovRunFrom mc (w 0) L (Fin.tail w)

omit [DecidableEq A] in
lemma isProb_markovRunFrom (mc : MarkovChain A) (start : A) (L : ℕ) :
    IsProb (markovRunFrom mc start L) := by
  induction L generalizing start with
  | zero =>
    refine ⟨fun _ => zero_le_one, ?_⟩
    rw [Fintype.sum_unique]
    rfl
  | succ L ih =>
    refine ⟨fun w => mul_nonneg ((mc.trans_prob start).nonneg (w 0))
      ((ih (w 0)).nonneg (Fin.tail w)), ?_⟩
    let e : (Fin (L + 1) → A) ≃ A × (Fin L → A) :=
      { toFun := fun w => (w 0, Fin.tail w)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun w => by
          funext t
          refine Fin.cases ?_ (fun i => ?_) t
          · simp [Fin.cons_zero]
          · simp [Fin.cons_succ, Fin.tail]
        right_inv := fun p => by
          ext t
          · simp [Fin.cons_zero]
          · simp [Fin.tail, Fin.cons_succ] }
    refine (Fintype.sum_equiv e
      (fun w => markovRunFrom mc start (L + 1) w)
      (fun p : A × (Fin L → A) => mc.trans start p.1 * markovRunFrom mc p.1 L p.2)
      (fun _ => rfl)).trans ?_
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : A, ∑ v : Fin L → A, mc.trans start a * markovRunFrom mc a L v =
        mc.trans start a := by
      intro a
      rw [← Finset.mul_sum, (ih a).sum_eq_one, mul_one]
    simp_rw [hinner]
    exact (mc.trans_prob start).sum_eq_one

/-- Path distribution of length `m` generated by `mc` starting from `mc.init`. -/
def markovPathDist (mc : MarkovChain A) : (m : ℕ) → (Fin m → A) → ℝ
  | 0, _ => 1
  | m + 1, x => mc.init (x 0) * markovRunFrom mc (x 0) m (Fin.tail x)

omit [DecidableEq A] in
lemma isProb_markovPathDist (mc : MarkovChain A) (m : ℕ) :
    IsProb (markovPathDist mc m) := by
  cases m with
  | zero =>
    refine ⟨fun _ => zero_le_one, ?_⟩
    rw [Fintype.sum_unique]; rfl
  | succ m =>
    refine ⟨fun x => mul_nonneg (mc.init_prob.nonneg (x 0))
      ((isProb_markovRunFrom mc (x 0) m).nonneg (Fin.tail x)), ?_⟩
    let e : (Fin (m + 1) → A) ≃ A × (Fin m → A) :=
      { toFun := fun x => (x 0, Fin.tail x)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun x => by
          funext t
          refine Fin.cases ?_ (fun i => ?_) t
          · simp [Fin.cons_zero]
          · simp [Fin.cons_succ, Fin.tail]
        right_inv := fun p => by
          ext t
          · simp [Fin.cons_zero]
          · simp [Fin.tail, Fin.cons_succ] }
    refine (Fintype.sum_equiv e
      (fun x => markovPathDist mc (m + 1) x)
      (fun p : A × (Fin m → A) => mc.init p.1 * markovRunFrom mc p.1 m p.2)
      (fun _ => rfl)).trans ?_
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : A, ∑ v : Fin m → A, mc.init a * markovRunFrom mc a m v = mc.init a := by
      intro a
      rw [← Finset.mul_sum, (isProb_markovRunFrom mc a m).sum_eq_one, mul_one]
    simp_rw [hinner]
    exact mc.init_prob.sum_eq_one

omit [DecidableEq A] in
/-- Congruence for `markovRunFrom` across provably equal lengths. -/
lemma markovRunFrom_congr (mc : MarkovChain A) (start : A) {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (v₁ : Fin n₁ → A) (v₂ : Fin n₂ → A)
    (hv : ∀ t : Fin n₂, v₁ (Fin.cast hn.symm t) = v₂ t) :
    markovRunFrom mc start n₁ v₁ = markovRunFrom mc start n₂ v₂ := by
  subst hn
  congr 1
  funext t
  exact hv t

omit [DecidableEq A] in
/-- Congruence for `markovPathDist` across provably equal lengths. -/
lemma markovPathDist_congr (mc : MarkovChain A) {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (v₁ : Fin n₁ → A) (v₂ : Fin n₂ → A)
    (hv : ∀ t : Fin n₂, v₁ (Fin.cast hn.symm t) = v₂ t) :
    markovPathDist mc n₁ v₁ = markovPathDist mc n₂ v₂ := by
  subst hn
  congr 1
  funext t
  exact hv t

omit [DecidableEq A] in
/-- Factorization of `markovRunFrom` across a split `a + L`. -/
lemma markovRunFrom_append (mc : MarkovChain A) (start : A) :
    ∀ (a L : ℕ) (u : Fin a → A) (w : Fin L → A),
      markovRunFrom mc start (a + L) (Fin.append u w) =
        markovRunFrom mc start a u *
          markovRunFrom mc (if h : a = 0 then start else u ⟨a - 1, by omega⟩) L w
  | 0, L, u, w => by
    simp only [markovRunFrom, ↓reduceDIte, one_mul]
    refine markovRunFrom_congr mc start (Nat.zero_add L) (Fin.append u w) w (fun t => ?_)
    have : Fin.cast (Nat.zero_add L).symm t = Fin.natAdd 0 t := by ext; simp
    rw [this, Fin.append_right]
  | a + 1, L, u, w => by
    have hlen : a + 1 + L = (a + L) + 1 := by omega
    let v : Fin ((a + L) + 1) → A := Fin.cons (u 0) (Fin.append (Fin.tail u) w)
    have hcongr : markovRunFrom mc start (a + 1 + L) (Fin.append u w) =
        markovRunFrom mc start ((a + L) + 1) v := by
      refine markovRunFrom_congr mc start hlen (Fin.append u w) v (fun t => ?_)
      refine Fin.cases ?_ (fun i => ?_) t
      · dsimp [v]
        rw [Fin.cons_zero]
        have : (0 : Fin (a + 1 + L)) = Fin.castAdd L (0 : Fin (a + 1)) := by
          ext; simp
        rw [this, Fin.append_left]
      · dsimp [v]
        rw [Fin.cons_succ]
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · rw [Fin.append_left]
          have : Fin.cast hlen.symm (Fin.castAdd L i₁).succ = Fin.castAdd L i₁.succ := by
            ext; simp
          rw [this, Fin.append_left]; rfl
        · rw [Fin.append_right]
          have : Fin.cast hlen.symm (Fin.natAdd a i₂).succ = Fin.natAdd (a + 1) i₂ := by
            ext; simp; omega
          rw [this, Fin.append_right]
    have hstep : markovRunFrom mc start ((a + L) + 1) v =
        mc.trans start (u 0) * markovRunFrom mc (u 0) (a + L) (Fin.append (Fin.tail u) w) := by
      simp [markovRunFrom, v]
    rw [hcongr, hstep, markovRunFrom_append mc (u 0) a L (Fin.tail u) w]
    change mc.trans start (u 0) * (markovRunFrom mc (u 0) a (Fin.tail u) * _) =
      (mc.trans start (u 0) * markovRunFrom mc (u 0) a (Fin.tail u)) * _
    rw [mul_assoc]
    congr 2
    by_cases ha0 : a = 0
    · subst ha0
      simp
    · simp only [Nat.add_eq_zero, one_ne_zero, and_false, ↓reduceDIte, ha0,
        Nat.add_sub_cancel]
      congr 1
      simp only [Fin.tail]
      congr 1
      ext
      simp only [Fin.val_succ]
      omega

omit [DecidableEq A] in
/-- Factorization of `markovPathDist` across a split `a + L` with `a ≥ 1`. -/
lemma markovPathDist_append (mc : MarkovChain A) {a L : ℕ} (ha : 1 ≤ a)
    (u : Fin a → A) (w : Fin L → A) :
    markovPathDist mc (a + L) (Fin.append u w) =
      markovPathDist mc a u * markovRunFrom mc (u ⟨a - 1, by omega⟩) L w := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hlen : k + 1 + L = (k + L) + 1 := by omega
  let v : Fin ((k + L) + 1) → A := Fin.cons (u 0) (Fin.append (Fin.tail u) w)
  have hcongr : markovPathDist mc (k + 1 + L) (Fin.append u w) =
      markovPathDist mc ((k + L) + 1) v := by
    refine markovPathDist_congr mc hlen (Fin.append u w) v (fun t => ?_)
    refine Fin.cases ?_ (fun i => ?_) t
    · dsimp [v]
      rw [Fin.cons_zero]
      have : (0 : Fin (k + 1 + L)) = Fin.castAdd L (0 : Fin (k + 1)) := by
        ext; simp
      rw [this, Fin.append_left]
    · dsimp [v]
      rw [Fin.cons_succ]
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · rw [Fin.append_left]
        have : Fin.cast hlen.symm (Fin.castAdd L i₁).succ = Fin.castAdd L i₁.succ := by
          ext; simp
        rw [this, Fin.append_left]; rfl
      · rw [Fin.append_right]
        have : Fin.cast hlen.symm (Fin.natAdd k i₂).succ = Fin.natAdd (k + 1) i₂ := by
          ext; simp; omega
        rw [this, Fin.append_right]
  have hstep : markovPathDist mc ((k + L) + 1) v =
      mc.init (u 0) * markovRunFrom mc (u 0) (k + L) (Fin.append (Fin.tail u) w) := by
    simp [markovPathDist, v]
  rw [hcongr, hstep, markovRunFrom_append mc (u 0) k L (Fin.tail u) w]
  change mc.init (u 0) * (markovRunFrom mc (u 0) k (Fin.tail u) * _) =
    (mc.init (u 0) * markovRunFrom mc (u 0) k (Fin.tail u)) * _
  rw [mul_assoc]
  congr 2
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · simp only [hk0, ↓reduceDIte, Nat.add_sub_cancel]
    congr 1
    simp only [Fin.tail]
    congr 1
    ext
    simp only [Fin.val_succ]
    omega

/-- Prefix marginal consistency: the prefix marginal of `markovPathDist mc m` on `Fin k → A`
    is `markovPathDist mc k`. -/
lemma prefixDist_markovPathDist (mc : MarkovChain A) {m k : ℕ} (hk : k ≤ m) :
    prefixDist (markovPathDist mc m) hk = markovPathDist mc k := by
  by_cases hk0 : k = 0
  · subst hk0
    funext u
    have h1 := (isProb_markovPathDist mc m).pushforward (prefixOf (Nat.zero_le m))
    have hsum := h1.sum_eq_one
    rw [Fintype.sum_unique] at hsum
    have huniq : default = u := funext (fun t => Fin.elim0 t)
    rw [huniq] at hsum
    exact hsum
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    obtain ⟨L, rfl⟩ : ∃ L, m = k + L := ⟨m - k, by omega⟩
    funext u
    have hsum := sum_prefixDist_append (markovPathDist mc (k + L)) (le_refl (k + L)) u
    rw [prefixDist_self] at hsum
    rw [← hsum]
    simp_rw [markovPathDist_append mc hk1 u]
    rw [← Finset.mul_sum, (isProb_markovRunFrom mc (u ⟨k - 1, by omega⟩) L).sum_eq_one, mul_one]

/-- Markov restart identity: for `a ≥ 1` and any prefix `u : Fin a → A` with positive
    `markovPathDist mc a u`, the conditional law of the next `L` letters under `markovPathDist mc m`
    equals the fresh `L`-step run `markovRunFrom mc (u ⟨a - 1, _⟩) L` restarted from the last
    letter of `u`. -/
theorem condBlock_markovPathDist (mc : MarkovChain A) {m a L : ℕ}
    (ha : 1 ≤ a) (h : a + L ≤ m) {u : Fin a → A}
    (hu : 0 < markovPathDist mc a u) :
    condBlock (markovPathDist mc m) h u =
      markovRunFrom mc (u ⟨a - 1, by omega⟩) L := by
  funext w
  unfold condBlock
  rw [prefixDist_markovPathDist mc h,
      prefixDist_markovPathDist mc (le_trans (Nat.le_add_right a L) h),
      markovPathDist_append mc ha u w]
  exact mul_div_cancel_left₀ _ hu.ne'

/-- Expected conditional TV bound comparing `μ`'s `r`-letter window (given prefix of length `a ≥ 1`
    ending `gap` steps before the window) against the last `r` letters of a fresh `(gap + r)`-step
    run of the reference Markov chain `mc` restarted from the last letter of the prefix. -/
theorem expected_condWindow_tv_markov_le {m a gap r : ℕ}
    (mc : MarkovChain A) {μ : (Fin m → A) → ℝ}
    (hμ : IsProb μ) (hac : AbsCont μ (markovPathDist mc m))
    (ha : 1 ≤ a) (h : a + (gap + r) ≤ m) :
    ∑ u : Fin a → A,
      prefixDist μ (le_trans (Nat.le_add_right a (gap + r)) h) u *
        tv (pushforward (lastR gap r) (condBlock μ h u))
           (pushforward (lastR gap r) (markovRunFrom mc (u ⟨a - 1, by omega⟩) (gap + r))) ≤
    Real.sqrt ((∑ j ∈ Finset.Ico a (a + (gap + r)), stepKL μ (markovPathDist mc m) j) / 2) := by
  set Q := markovPathDist mc m
  set ha' := le_trans (Nat.le_add_right a (gap + r)) h
  have hQ : IsProb Q := isProb_markovPathDist mc m
  have hac_a : AbsCont (prefixDist μ ha') (prefixDist Q ha') :=
    hac.pushforward _ hQ.nonneg
  have heq :
      ∑ u : Fin a → A,
        prefixDist μ ha' u *
          tv (pushforward (lastR gap r) (condBlock μ h u))
             (pushforward (lastR gap r) (markovRunFrom mc (u ⟨a - 1, by omega⟩) (gap + r))) =
      ∑ u : Fin a → A,
        prefixDist μ ha' u *
          tv (pushforward (lastR gap r) (condBlock μ h u))
             (pushforward (lastR gap r) (condBlock Q h u)) := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases h0 : prefixDist μ ha' u = 0
    · rw [h0, zero_mul, zero_mul]
    · have hμu_pos : 0 < prefixDist μ ha' u :=
        lt_of_le_of_ne (pushforward_nonneg _ hμ.nonneg u) (Ne.symm h0)
      have hQu_pos : 0 < markovPathDist mc a u := by
        rw [← prefixDist_markovPathDist mc ha']
        exact hac_a.pos_of_pos (pushforward_nonneg _ hQ.nonneg) hμu_pos
      rw [condBlock_markovPathDist mc ha h hQu_pos]
  rw [heq]
  exact expected_condWindow_tv_le hμ hQ hac h

end MarkovChain

/-! ## 6. Window overlap counting and random-start average conditional TV bounds -/

section WindowOverlap

/-- Overlap count bound: for `s ≥ 1`, `r ≥ 1`, `r ≤ m`, and any coordinate `j`,
    at most `r + s - 1` starts `i ∈ Icc s (m - r)` have `j ∈ Ico (i - s + 1) (i + r)`. -/
lemma window_overlap_card_le {m r s : ℕ} (hs : 1 ≤ s) (j : ℕ) :
    ((Finset.Icc s (m - r)).filter (fun i => j ∈ Finset.Ico (i - s + 1) (i + r))).card ≤
      r + s - 1 := by
  have hsub :
      (Finset.Icc s (m - r)).filter (fun i => j ∈ Finset.Ico (i - s + 1) (i + r)) ⊆
        Finset.Ico (j + 1 - r) (j + s) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hi ⊢
    omega
  calc
    ((Finset.Icc s (m - r)).filter (fun i => j ∈ Finset.Ico (i - s + 1) (i + r))).card
      ≤ (Finset.Ico (j + 1 - r) (j + s)).card := Finset.card_le_card hsub
    _ = j + s - (j + 1 - r) := Nat.card_Ico _ _
    _ ≤ r + s - 1 := by omega

/-- Double-sum overlap inequality for nonnegative step KL terms `e : ℕ → ℝ`:
    `∑_{i ∈ Icc s (m - r)} ∑_{j ∈ Ico (i - s + 1) (i + r)} e j ≤ (r + s - 1) * ∑_{j < m} e j`. -/
lemma sum_window_overlap_le {m r s : ℕ} (hs : 1 ≤ s) (hrm : r ≤ m)
    {e : ℕ → ℝ} (he : ∀ j, 0 ≤ e j) :
    ∑ i ∈ Finset.Icc s (m - r), ∑ j ∈ Finset.Ico (i - s + 1) (i + r), e j ≤
      ((r + s - 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range m, e j := by
  have hsub_range : ∀ i ∈ Finset.Icc s (m - r),
      Finset.Ico (i - s + 1) (i + r) ⊆ Finset.range m := by
    intro i hi j hj
    simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_range] at hi hj ⊢
    omega
  calc
    ∑ i ∈ Finset.Icc s (m - r), ∑ j ∈ Finset.Ico (i - s + 1) (i + r), e j
      = ∑ i ∈ Finset.Icc s (m - r),
          ∑ j ∈ Finset.range m, if j ∈ Finset.Ico (i - s + 1) (i + r) then e j else 0 := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [← Finset.sum_filter]
          congr 1
          ext j
          simp only [Finset.mem_filter]
          exact ⟨fun hj => ⟨hsub_range i hi hj, hj⟩, fun h => h.2⟩
    _ = ∑ j ∈ Finset.range m,
          ∑ i ∈ Finset.Icc s (m - r), if j ∈ Finset.Ico (i - s + 1) (i + r) then e j else 0 :=
          Finset.sum_comm
    _ = ∑ j ∈ Finset.range m,
          (((Finset.Icc s (m - r)).filter
            (fun i => j ∈ Finset.Ico (i - s + 1) (i + r))).card : ℝ) * e j := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range m, ((r + s - 1 : ℕ) : ℝ) * e j := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (window_overlap_card_le hs j)) (he j)
    _ = ((r + s - 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range m, e j :=
          (Finset.mul_sum _ _ _).symm

/-- Corollary for `stepKL`: summing the window conditional KL over valid starts `i ∈ Icc s (m - r)`
    is bounded by `(r + s - 1) * kl μ Q`. -/
lemma sum_window_stepKL_le {A : Type*} [Fintype A] [DecidableEq A]
    {m r s : ℕ} {μ Q : (Fin m → A) → ℝ}
    (hμ : IsProb μ) (hQ : IsProb Q) (hac : AbsCont μ Q)
    (hs : 1 ≤ s) (hrm : r ≤ m) :
    ∑ i ∈ Finset.Icc s (m - r), ∑ j ∈ Finset.Ico (i - s + 1) (i + r), stepKL μ Q j ≤
      ((r + s - 1 : ℕ) : ℝ) * kl μ Q := by
  rw [kl_eq_sum_stepKL hμ hQ hac]
  exact sum_window_overlap_le hs hrm (stepKL_nonneg hμ hQ hac)

end WindowOverlap

/-! ## 7. Main Theorem 4 window TV bounds -/

section MainTheorem4

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Expected conditional TV error at window start `i` (`s ≤ i ≤ m - r`), comparing the `r`-letter
    window `X_i, ..., X_{i+r-1}` under `μ` (conditioned on the prefix `X_0, ..., X_{i-s}` of length
    `i - s + 1`) against the last `r` letters of a fresh `(s + r - 1)`-step run of the reference
    Markov chain `mc` restarted from `X_{i-s}`. -/
noncomputable def condWindowTV {m : ℕ} (r s : ℕ) (mc : MarkovChain A) (μ : (Fin m → A) → ℝ)
    (i : ℕ) : ℝ :=
  if h : s ≤ i ∧ i + r ≤ m ∧ 1 ≤ s then
    let a := i - s + 1
    let gap := s - 1
    have hlen : a + (gap + r) ≤ m := by omega
    have ha : 1 ≤ a := by omega
    ∑ u : Fin a → A,
      prefixDist μ (le_trans (Nat.le_add_right a (gap + r)) hlen) u *
        tv (pushforward (lastR gap r) (condBlock μ hlen u))
           (pushforward (lastR gap r) (markovRunFrom mc (u ⟨a - 1, by omega⟩) (gap + r)))
  else 1

lemma condWindowTV_nonneg {m : ℕ} (r s : ℕ) (mc : MarkovChain A) {μ : (Fin m → A) → ℝ}
    (hμ : IsProb μ) (i : ℕ) : 0 ≤ condWindowTV r s mc μ i := by
  unfold condWindowTV
  split_ifs with h
  · apply Finset.sum_nonneg
    intro u _
    exact mul_nonneg (pushforward_nonneg _ hμ.nonneg u) (tv_nonneg _ _)
  · exact zero_le_one

lemma condWindowTV_le_one {m : ℕ} (r s : ℕ) (mc : MarkovChain A) {μ : (Fin m → A) → ℝ}
    (hμ : IsProb μ) (i : ℕ) : condWindowTV r s mc μ i ≤ 1 := by
  unfold condWindowTV
  split_ifs with h
  · set a := i - s + 1
    set gap := s - 1
    have hlen : a + (gap + r) ≤ m := by omega
    have ha' := le_trans (Nat.le_add_right a (gap + r)) hlen
    have hμa : IsProb (prefixDist μ ha') := hμ.pushforward (prefixOf ha')
    calc
      ∑ u : Fin a → A,
          prefixDist μ ha' u *
            tv (pushforward (lastR gap r) (condBlock μ hlen u))
               (pushforward (lastR gap r) (markovRunFrom mc (u ⟨a - 1, by omega⟩) (gap + r)))
        ≤ ∑ u : Fin a → A, prefixDist μ ha' u := by
            apply Finset.sum_le_sum
            intro u _
            by_cases h0 : prefixDist μ ha' u = 0
            · rw [h0, zero_mul]
            · have hpos : 0 < prefixDist μ ha' u := lt_of_le_of_ne (hμa.nonneg u) (Ne.symm h0)
              have htv1 : tv (pushforward (lastR gap r) (condBlock μ hlen u))
                  (pushforward (lastR gap r)
                    (markovRunFrom mc (u ⟨a - 1, by omega⟩) (gap + r))) ≤ 1 :=
                tv_le_one
                  ((isProb_condBlock hμ hlen hpos).pushforward _)
                  ((isProb_markovRunFrom mc _ _).pushforward _)
              calc prefixDist μ ha' u * _ ≤ prefixDist μ ha' u * 1 :=
                    mul_le_mul_of_nonneg_left htv1 hpos.le
                _ = prefixDist μ ha' u := mul_one _
      _ = 1 := hμa.sum_eq_one
  · exact le_refl 1

lemma condWindowTV_le_sqrt {m : ℕ} (r s : ℕ) (mc : MarkovChain A) {μ : (Fin m → A) → ℝ}
    (hμ : IsProb μ) (hac : AbsCont μ (markovPathDist mc m))
    (hs : 1 ≤ s) {i : ℕ} (hi1 : s ≤ i) (hi2 : i + r ≤ m) :
    condWindowTV r s mc μ i ≤
      Real.sqrt ((∑ j ∈ Finset.Ico (i - s + 1) (i + r),
        stepKL μ (markovPathDist mc m) j) / 2) := by
  unfold condWindowTV
  rw [dif_pos ⟨hi1, hi2, hs⟩]
  have ha : 1 ≤ i - s + 1 := by omega
  have hlen : (i - s + 1) + ((s - 1) + r) ≤ m := by omega
  have hbound := expected_condWindow_tv_markov_le mc hμ hac ha hlen
  have hidx : (i - s + 1) + ((s - 1) + r) = i + r := by omega
  simpa [hidx] using hbound

/-- **Main Theorem 1 (Valid-start average conditional TV bound)**:
    Averaging over all valid window starts `i ∈ Icc s (m - r)` (`N_valid = m - r - s + 1 ≥ 1`),
    the average expected conditional TV between `μ`'s `r`-letter window given the past ending
    `s` steps earlier and a fresh run of the reference Markov chain `mc` restarted from that past
    letter is bounded by `√((r + s - 1) * D_KL(μ ‖ Q) / (2 * (m - r - s + 1)))`. -/
theorem avg_condWindow_tv_markov_le {m r s : ℕ}
    (mc : MarkovChain A) {μ : (Fin m → A) → ℝ}
    (hμ : IsProb μ) (hac : AbsCont μ (markovPathDist mc m))
    (hs : 1 ≤ s) (hsmr : s + r ≤ m) :
    (∑ i ∈ Finset.Icc s (m - r), condWindowTV r s mc μ i) / ((m - r - s + 1 : ℕ) : ℝ) ≤
      Real.sqrt (((r + s - 1 : ℕ) : ℝ) * kl μ (markovPathDist mc m) /
        (2 * ((m - r - s + 1 : ℕ) : ℝ))) := by
  set S := Finset.Icc s (m - r)
  have hcard : S.card = m - r - s + 1 := by
    dsimp [S]
    rw [Nat.card_Icc]
    omega
  have hS_ne : S.Nonempty := ⟨s, Finset.mem_Icc.mpr ⟨le_refl s, by omega⟩⟩
  have hcard_pos : (0 : ℝ) < (m - r - s + 1 : ℕ) := by
    exact Nat.cast_pos.mpr (by omega)
  let klWin : ℕ → ℝ := fun i =>
    (∑ j ∈ Finset.Ico (i - s + 1) (i + r), stepKL μ (markovPathDist mc m) j) / 2
  have hklWin_nonneg : ∀ i ∈ S, 0 ≤ klWin i := by
    intro i _
    exact div_nonneg
      (Finset.sum_nonneg (fun j _ => stepKL_nonneg hμ (isProb_markovPathDist mc m) hac j))
      (by norm_num)
  have h1 : ∑ i ∈ S, condWindowTV r s mc μ i ≤ ∑ i ∈ S, Real.sqrt (klWin i) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    exact condWindowTV_le_sqrt r s mc hμ hac hs hi'.1 (by omega)
  have h2 : (∑ i ∈ S, Real.sqrt (klWin i)) / (S.card : ℝ) ≤
      Real.sqrt ((∑ i ∈ S, klWin i) / (S.card : ℝ)) :=
    jensen_sqrt_avg hS_ne hklWin_nonneg
  have h3 : (∑ i ∈ S, klWin i) / (S.card : ℝ) ≤
      ((r + s - 1 : ℕ) : ℝ) * kl μ (markovPathDist mc m) / (2 * (S.card : ℝ)) := by
    have hsum_kl : ∑ i ∈ S, klWin i =
        (∑ i ∈ S, ∑ j ∈ Finset.Ico (i - s + 1) (i + r),
          stepKL μ (markovPathDist mc m) j) / 2 := by
      dsimp [klWin]
      rw [← Finset.sum_div]
    rw [hsum_kl, div_div]
    exact div_le_div_of_nonneg_right
      (sum_window_stepKL_le hμ (isProb_markovPathDist mc m) hac hs (by omega))
      (by positivity)
  calc
    (∑ i ∈ S, condWindowTV r s mc μ i) / ((m - r - s + 1 : ℕ) : ℝ)
      = (∑ i ∈ S, condWindowTV r s mc μ i) / (S.card : ℝ) := by rw [hcard]
    _ ≤ (∑ i ∈ S, Real.sqrt (klWin i)) / (S.card : ℝ) :=
        div_le_div_of_nonneg_right h1 (by rw [hcard]; exact hcard_pos.le)
    _ ≤ Real.sqrt ((∑ i ∈ S, klWin i) / (S.card : ℝ)) := h2
    _ ≤ Real.sqrt (((r + s - 1 : ℕ) : ℝ) * kl μ (markovPathDist mc m) / (2 * (S.card : ℝ))) :=
        Real.sqrt_le_sqrt h3
    _ = Real.sqrt (((r + s - 1 : ℕ) : ℝ) * kl μ (markovPathDist mc m) /
          (2 * ((m - r - s + 1 : ℕ) : ℝ))) := by rw [hcard]

/-- **Main Theorem 2 (Full random-start average conditional TV bound)**:
    Averaging over ALL `m - r + 1` window starts `i ∈ Finset.range (m - r + 1)` (ignoring the
    first `s` starts at cost `s / (m - r + 1)` since `TV ≤ 1`),
    `(1 / (m - r + 1)) ∑_{i=0}^{m-r} condWindowTV r s mc μ i ≤ s / (m - r + 1) + √((r + s) * D_KL(μ ‖ Q) / (2 * (m - r + 1)))`. -/
theorem full_avg_condWindow_tv_markov_le {m r s : ℕ}
    (mc : MarkovChain A) {μ : (Fin m → A) → ℝ}
    (hμ : IsProb μ) (hac : AbsCont μ (markovPathDist mc m))
    (hs : 1 ≤ s) (hrm : r ≤ m) :
    (∑ i ∈ Finset.range (m - r + 1), condWindowTV r s mc μ i) / ((m - r + 1 : ℕ) : ℝ) ≤
      (s : ℝ) / ((m - r + 1 : ℕ) : ℝ) +
        Real.sqrt (((r + s : ℕ) : ℝ) * kl μ (markovPathDist mc m) /
          (2 * ((m - r + 1 : ℕ) : ℝ))) := by
  have hN_pos : (0 : ℝ) < ((m - r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hsmr : s + r ≤ m
  · have hsplit : Finset.range (m - r + 1) = Finset.range s ∪ Finset.Icc s (m - r) := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range s) (Finset.Icc s (m - r)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_range, Finset.mem_Icc] at hi1 hi2
      omega
    rw [hsplit, Finset.sum_union hdisj, add_div]
    have hhead : (∑ i ∈ Finset.range s, condWindowTV r s mc μ i) / ((m - r + 1 : ℕ) : ℝ) ≤
        (s : ℝ) / ((m - r + 1 : ℕ) : ℝ) := by
      apply div_le_div_of_nonneg_right _ hN_pos.le
      calc
        ∑ i ∈ Finset.range s, condWindowTV r s mc μ i
          ≤ ∑ _i ∈ Finset.range s, (1 : ℝ) :=
            Finset.sum_le_sum (fun i _ => condWindowTV_le_one r s mc hμ i)
        _ = (s : ℝ) := by simp
    have htail_avg := avg_condWindow_tv_markov_le mc hμ hac hs hsmr
    set N : ℝ := ((m - r + 1 : ℕ) : ℝ)
    set N1 : ℝ := ((m - r - s + 1 : ℕ) : ℝ)
    have hN1_pos : 0 < N1 := Nat.cast_pos.mpr (by omega)
    have hN1_le_N : N1 ≤ N := Nat.cast_le.mpr (by omega)
    have hkl_nonneg : 0 ≤ kl μ (markovPathDist mc m) :=
      kl_nonneg hμ (isProb_markovPathDist mc m) hac
    have hrs_le : ((r + s - 1 : ℕ) : ℝ) ≤ ((r + s : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have htail : (∑ i ∈ Finset.Icc s (m - r), condWindowTV r s mc μ i) / N ≤
        Real.sqrt (((r + s : ℕ) : ℝ) * kl μ (markovPathDist mc m) / (2 * N)) := by
      have hrew : (∑ i ∈ Finset.Icc s (m - r), condWindowTV r s mc μ i) / N =
          (N1 / N) * ((∑ i ∈ Finset.Icc s (m - r), condWindowTV r s mc μ i) / N1) := by
        field_simp [hN_pos.ne', hN1_pos.ne']
        ring
      rw [hrew]
      calc
        (N1 / N) * ((∑ i ∈ Finset.Icc s (m - r), condWindowTV r s mc μ i) / N1)
          ≤ (N1 / N) * Real.sqrt (((r + s - 1 : ℕ) : ℝ) * kl μ (markovPathDist mc m) / (2 * N1)) :=
            mul_le_mul_of_nonneg_left htail_avg (div_nonneg hN1_pos.le hN_pos.le)
        _ = Real.sqrt ((N1 / N) ^ 2 *
              (((r + s - 1 : ℕ) : ℝ) * kl μ (markovPathDist mc m) / (2 * N1))) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hN1_pos.le hN_pos.le)]
        _ = Real.sqrt ((N1 / N) *
              (((r + s - 1 : ℕ) : ℝ) * kl μ (markovPathDist mc m) / (2 * N))) := by
            congr 1; field_simp [hN_pos.ne', hN1_pos.ne']; ring
        _ ≤ Real.sqrt (1 * (((r + s : ℕ) : ℝ) * kl μ (markovPathDist mc m) / (2 * N))) := by
            apply Real.sqrt_le_sqrt
            have hfrac_le1 : N1 / N ≤ 1 := (div_le_one hN_pos).mpr hN1_le_N
            have hinner_le :
                ((r + s - 1 : ℕ) : ℝ) * kl μ (markovPathDist mc m) / (2 * N) ≤
                ((r + s : ℕ) : ℝ) * kl μ (markovPathDist mc m) / (2 * N) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hrs_le hkl_nonneg) (by positivity)
            calc
              (N1 / N) * (((r + s - 1 : ℕ) : ℝ) * kl μ (markovPathDist mc m) / (2 * N))
                ≤ 1 * (((r + s - 1 : ℕ) : ℝ) * kl μ (markovPathDist mc m) / (2 * N)) :=
                  mul_le_mul_of_nonneg_right hfrac_le1 (by positivity)
              _ ≤ 1 * (((r + s : ℕ) : ℝ) * kl μ (markovPathDist mc m) / (2 * N)) :=
                  mul_le_mul_of_nonneg_left hinner_le zero_le_one
        _ = Real.sqrt (((r + s : ℕ) : ℝ) * kl μ (markovPathDist mc m) / (2 * N)) := by
            rw [one_mul]
    linarith
  · -- When `s > m - r`, `s / (m - r + 1) ≥ 1`, so the trivial bound `≤ 1` suffices.
    have h1 : (∑ i ∈ Finset.range (m - r + 1), condWindowTV r s mc μ i) / ((m - r + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hN_pos]
      calc
        ∑ i ∈ Finset.range (m - r + 1), condWindowTV r s mc μ i
          ≤ ∑ _i ∈ Finset.range (m - r + 1), (1 : ℝ) :=
            Finset.sum_le_sum (fun i _ => condWindowTV_le_one r s mc hμ i)
        _ = ((m - r + 1 : ℕ) : ℝ) := by simp
    have h2 : (1 : ℝ) ≤ (s : ℝ) / ((m - r + 1 : ℕ) : ℝ) := by
      rw [one_le_div hN_pos]
      exact Nat.cast_le.mpr (by omega)
    have h3 : 0 ≤ Real.sqrt (((r + s : ℕ) : ℝ) * kl μ (markovPathDist mc m) /
        (2 * ((m - r + 1 : ℕ) : ℝ))) := Real.sqrt_nonneg _
    linarith

/-- **Main Theorem 3 (Uniform word law with pointwise reference bound, matching Theorem 4)**:
    Let `μ` be uniform on a nonempty set `S` of paths of length `m` (e.g., diameter-minimizing
    words of count `|S| = E(n)`), and let `mc` be a reference Markov chain with
    `∀ x ∈ S, 0 < markovPathDist mc m x` and `∀ x ∈ S, -Real.log (markovPathDist mc m x) ≤ B`.
    Then `D_KL(μ ‖ Q) ≤ B - Real.log |S|`, and the full random-start average conditional TV bound
    holds with `B - Real.log |S|` in place of `D_KL(μ ‖ Q)`. -/
theorem theorem4_uniform_window_tv_bound {m r s : ℕ}
    (mc : MarkovChain A) {S : Finset (Fin m → A)} (hS : S.Nonempty)
    {B : ℝ}
    (hQ_pos : ∀ x ∈ S, 0 < markovPathDist mc m x)
    (hQ_bound : ∀ x ∈ S, -Real.log (markovPathDist mc m x) ≤ B)
    (hs : 1 ≤ s) (hrm : r ≤ m) :
    let μ : (Fin m → A) → ℝ := fun x => if x ∈ S then (1 : ℝ) / S.card else 0
    kl μ (markovPathDist mc m) ≤ B - Real.log (S.card : ℝ) ∧
    (∑ i ∈ Finset.range (m - r + 1), condWindowTV r s mc μ i) / ((m - r + 1 : ℕ) : ℝ) ≤
      (s : ℝ) / ((m - r + 1 : ℕ) : ℝ) +
        Real.sqrt (((r + s : ℕ) : ℝ) * (B - Real.log (S.card : ℝ)) /
          (2 * ((m - r + 1 : ℕ) : ℝ))) := by
  intro μ
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hμ : IsProb μ := by
    refine ⟨fun x => ?_, ?_⟩
    · dsimp [μ]; split_ifs; exact div_nonneg zero_le_one hcard_pos.le; exact le_refl 0
    · dsimp [μ]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      field_simp [hcard_pos.ne']
  have hac : AbsCont μ (markovPathDist mc m) := by
    intro x hx
    have hxS : x ∈ S := by
      by_contra hnot
      exact hx (by simp [μ, hnot])
    exact (hQ_pos x hxS).ne'
  have hkl_le : kl μ (markovPathDist mc m) ≤ B - Real.log (S.card : ℝ) := by
    rw [kl_uniform_eq hS hQ_pos]
    have hE : ∑ x : Fin m → A, μ x * (-Real.log (markovPathDist mc m x)) ≤ B := by
      calc
        ∑ x : Fin m → A, μ x * (-Real.log (markovPathDist mc m x))
          ≤ ∑ x : Fin m → A, μ x * B := by
              apply Finset.sum_le_sum
              intro x _
              by_cases hx : x ∈ S
              · exact mul_le_mul_of_nonneg_left (hQ_bound x hx) (hμ.nonneg x)
              · have h0 : μ x = 0 := if_neg hx
                rw [h0, zero_mul, zero_mul]
        _ = (∑ x : Fin m → A, μ x) * B := (Finset.sum_mul _ _ _).symm
        _ = B := by rw [hμ.sum_eq_one, one_mul]
    linarith
  refine ⟨hkl_le, ?_⟩
  have hmain := full_avg_condWindow_tv_markov_le mc hμ hac hs hrm
  have hN_pos : (0 : ℝ) < ((m - r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_mono :
      Real.sqrt (((r + s : ℕ) : ℝ) * kl μ (markovPathDist mc m) /
        (2 * ((m - r + 1 : ℕ) : ℝ))) ≤
      Real.sqrt (((r + s : ℕ) : ℝ) * (B - Real.log (S.card : ℝ)) /
        (2 * ((m - r + 1 : ℕ) : ℝ))) := by
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hkl_le (Nat.cast_nonneg _))
      (by positivity)
  linarith

end MainTheorem4

end RulerWindowTV

#print axioms RulerWindowTV.pinsker
#print axioms RulerWindowTV.kl_eq_sum_stepKL
#print axioms RulerWindowTV.condBlock_markovPathDist
#print axioms RulerWindowTV.window_overlap_card_le
#print axioms RulerWindowTV.avg_condWindow_tv_markov_le
#print axioms RulerWindowTV.full_avg_condWindow_tv_markov_le
#print axioms RulerWindowTV.theorem4_uniform_window_tv_bound
