import Probability.Windows.WindowTV

/-!
# Two-Step Minorization, Mixing TV Bounds, and Trajectory Window TV for the Discrete Reference Chain (`optimal.md`, Theorem 4)

This file independently formalizes the Markov-chain mixing component of Theorem 4 in `optimal.md`
(Section 5 & Section 6, "A growing window in total variation"), and composes it directly with the
KL-chain-rule / Pinsker window TV bounds in `WindowTV.lean`.

## What is formalized from first principles

1. **General finite Markov transition operator, multi-step kernels, and Doeblin mixing**:
   - `dirac`, `pushStep`, `stepDist`, `kernelPow`, `IsStationary`.
   - `tv_pushStep_le` (one-step TV non-expansiveness) and `tv_stepDist_le`.
   - `DoeblinMinorization mc k α ν`: `k`-step common lower bound `α * ν z ≤ kernelPow mc k x z`.
   - `tv_stepDist_doeblin_step`: `tv (stepDist mc p k) (stepDist mc q k) ≤ (1 - α) * tv p q`.
   - `tv_stepDist_doeblin` and `tv_stepDist_doeblin_le_pow`:
     `tv (stepDist mc p t) (stepDist mc q t) ≤ (1 - α) ^ (t / k) * tv p q ≤ (1 - α) ^ (t / k)`.

2. **Discrete reference chain `Q` on `[1, K + 1]` (`Fin (K + 1)`)**:
   - `refAllowed K x y`: `(x.1 + 1) + (y.1 + 1) ≥ K`, proved equivalent (`refAllowed_iff_max`) to
     `y.1 + 1 ∈ [max 1 (K - (x.1 + 1)), K + 1]`.
   - `refChain K : MarkovChain (Fin (K + 1))`: uniform initial letter on `[1, K + 1]` and uniform
     transition over allowed successors `refNeighbors K x` (whose cardinality is `min (x.1 + 3) (K + 1)`).
   - `refStationary K`: exact reversible stationary distribution proportional to `refDeg K x`,
     proved via detailed balance (`refChain_detailed_balance`, `isStationary_refStationary`).
   - **Two-step common lower bound** (`refChain_two_step_lower_bound`, `refChain_doeblin`):
     using the upper-half set `upperHalf K = {y | K ≤ 2 * (y.1 + 1)}` (which satisfies
     `K + 1 ≤ 2 * (upperHalf K).card` via `Fin.rev`), for every `K : ℕ` and every
     `x, z : Fin (K + 1)`,
     `(1 / 4 : ℝ) * upperHalfUnif K z ≤ kernelPow (refChain K) 2 x z`.
   - **Mixing TV bounds** (`refChain_tv_mixing`, `refChain_tv_mixing_le`, `refChain_tv_mixing_exp`,
     `refChain_tv_to_stationary`):
     `tv (stepDist (refChain K) p t) (stepDist (refChain K) q t) ≤ (3 / 4 : ℝ) ^ (t / 2)`
     and `≤ (4 / 3 : ℝ) * Real.exp (-(Real.log (4 / 3) / 2) * t)`.

3. **Trajectory window TV and direct composition with `WindowTV.lean`**:
   - `markovPathFromDist` and `markovRunFromDist`.
   - `tv_markovPathFromDist_le`: TV distance between `r`-step trajectories of `mc` from two initial
     distributions `p, q` is at most `tv p q` (and equals `tv p q` for `r ≥ 1`).
   - `pushforward_lastR_markovRunFrom`: projecting `markovRunFrom mc start (gap + r)` via
     `WindowTV.lastR gap r` yields `markovPathFromDist mc (stepDist mc (dirac start) (gap + 1)) r`.
   - `tv_window_markovRunFrom_le_doeblin` and `refChain_window_tv_le` /
     `refChain_window_tv_stationary_le`: replacing the restarted past letter `start` by any
     initial distribution `ρ` (in particular `refStationary K` or the rounded continuous stationary
     law) changes the `r`-letter window by at most `(3 / 4 : ℝ) ^ ((gap + 1) / 2)`.
   - `condWindowTVToTarget`, `avg_condWindowTVToTarget_doeblin_le`,
     `full_avg_condWindowTVToTarget_doeblin_le`, `theorem4_refChain_full_avg_condWindow_tv_le`,
     `theorem4_refChain_stationary_condWindow_tv_le`, and
     `theorem4_refChain_uniform_stationary_condWindow_tv_le`: direct triangle-inequality
     composition with `RulerWindowTV.avg_condWindow_tv_markov_le`,
     `RulerWindowTV.full_avg_condWindow_tv_markov_le`, and
     `RulerWindowTV.theorem4_uniform_window_tv_bound`.
   - `jointRandWindow`, `indepRandWindow`, `tv_jointRandWindow_le_avg_condWindowTVToTarget`, and
     `theorem4_refChain_jointRandWindow_tv_le`: unconditional joint TV bound between
     `(I, X_I, ..., X_{I+r-1})` and `(I, W_1, ..., W_r)` with `I` uniform and independent of the
     stationary (or `ρ`-started) discrete reference window.

## Remaining gaps relative to full Theorem 4 in `optimal.md`

- The entropy upper bound `kl μ Q = O(m^(37/40))` from Theorem 3 (Sections 1–5 of `optimal.md`)
  is taken as an input (or via the pointwise log-probability bound `B` in
  `theorem4_refChain_uniform_stationary_condWindow_tv_le`).
- The step-by-step maximal coupling between the discrete chain `refChain K` and the rounded
  continuous chain `(⌈(K+1) Y_j⌉)` at TV cost `O((s + r) / K)` is outside the scope of this file.
-/

namespace RulerMixing

open RulerWindowTV Finset BigOperators

/-! ## 1. General Markov transition operator, multi-step kernels, and Doeblin mixing -/

section GeneralMixing

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Point mass (Dirac) distribution at `x : A`. -/
def dirac (x : A) (y : A) : ℝ :=
  if y = x then 1 else 0

lemma isProb_dirac (x : A) : IsProb (dirac x) where
  nonneg y := by unfold dirac; split_ifs <;> norm_num
  sum_eq_one := by unfold dirac; simp

/-- One-step pushforward of a distribution `p : A → ℝ` through Markov chain `mc`. -/
def pushStep (mc : MarkovChain A) (p : A → ℝ) (z : A) : ℝ :=
  ∑ y : A, p y * mc.trans y z

omit [DecidableEq A] in
lemma isProb_pushStep (mc : MarkovChain A) {p : A → ℝ} (hp : IsProb p) :
    IsProb (pushStep mc p) where
  nonneg z := Finset.sum_nonneg (fun y _ => mul_nonneg (hp.nonneg y) ((mc.trans_prob y).nonneg z))
  sum_eq_one := by
    unfold pushStep
    rw [Finset.sum_comm]
    have hinner : ∀ y : A, ∑ z : A, p y * mc.trans y z = p y := by
      intro y
      rw [← Finset.mul_sum, (mc.trans_prob y).sum_eq_one, mul_one]
    simp_rw [hinner]
    exact hp.sum_eq_one

omit [DecidableEq A] in
/-- One-step Markov evolution is non-expansive in total variation distance. -/
lemma tv_pushStep_le (mc : MarkovChain A) (p q : A → ℝ) :
    tv (pushStep mc p) (pushStep mc q) ≤ tv p q := by
  unfold tv pushStep
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    ∑ z : A, |∑ y : A, p y * mc.trans y z - ∑ y : A, q y * mc.trans y z|
      = ∑ z : A, |∑ y : A, (p y - q y) * mc.trans y z| := by
          refine Finset.sum_congr rfl (fun z _ => ?_)
          rw [← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl (fun y _ => ?_)
          ring
    _ ≤ ∑ z : A, ∑ y : A, |(p y - q y) * mc.trans y z| :=
          Finset.sum_le_sum (fun z _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ z : A, ∑ y : A, |p y - q y| * mc.trans y z := by
          refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun y _ => ?_))
          rw [abs_mul, abs_of_nonneg ((mc.trans_prob y).nonneg z)]
    _ = ∑ y : A, ∑ z : A, |p y - q y| * mc.trans y z := Finset.sum_comm
    _ = ∑ y : A, |p y - q y| := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [← Finset.mul_sum, (mc.trans_prob y).sum_eq_one, mul_one]

/-- Distribution after `t` steps of `mc` starting from initial distribution `p`. -/
def stepDist (mc : MarkovChain A) (p : A → ℝ) : ℕ → (A → ℝ)
  | 0 => p
  | t + 1 => pushStep mc (stepDist mc p t)

omit [DecidableEq A] in
lemma isProb_stepDist (mc : MarkovChain A) {p : A → ℝ} (hp : IsProb p) (t : ℕ) :
    IsProb (stepDist mc p t) := by
  induction t with
  | zero => exact hp
  | succ t ih => exact isProb_pushStep mc ih

omit [DecidableEq A] in
lemma stepDist_add (mc : MarkovChain A) (p : A → ℝ) (s t : ℕ) :
    stepDist mc p (s + t) = stepDist mc (stepDist mc p s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change pushStep mc (stepDist mc p (s + t)) = pushStep mc (stepDist mc (stepDist mc p s) t)
    rw [ih]

omit [DecidableEq A] in
lemma tv_stepDist_le (mc : MarkovChain A) (p q : A → ℝ) (t : ℕ) :
    tv (stepDist mc p t) (stepDist mc q t) ≤ tv p q := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact le_trans (tv_pushStep_le mc _ _) ih

/-- The `t`-step transition kernel `P^t(x, z) = (stepDist mc (dirac x) t) z`. -/
def kernelPow (mc : MarkovChain A) (t : ℕ) (x z : A) : ℝ :=
  stepDist mc (dirac x) t z

lemma kernelPow_nonneg (mc : MarkovChain A) (t : ℕ) (x z : A) :
    0 ≤ kernelPow mc t x z :=
  (isProb_stepDist mc (isProb_dirac x) t).nonneg z

lemma sum_kernelPow (mc : MarkovChain A) (t : ℕ) (x : A) :
    ∑ z : A, kernelPow mc t x z = 1 :=
  (isProb_stepDist mc (isProb_dirac x) t).sum_eq_one

lemma kernelPow_zero (mc : MarkovChain A) (x z : A) :
    kernelPow mc 0 x z = if z = x then 1 else 0 :=
  rfl

lemma kernelPow_one (mc : MarkovChain A) (x z : A) :
    kernelPow mc 1 x z = mc.trans x z := by
  change ∑ y : A, dirac x y * mc.trans y z = mc.trans x z
  unfold dirac
  simp

lemma kernelPow_two (mc : MarkovChain A) (x z : A) :
    kernelPow mc 2 x z = ∑ y : A, mc.trans x y * mc.trans y z := by
  change ∑ y : A, kernelPow mc 1 x y * mc.trans y z = ∑ y : A, mc.trans x y * mc.trans y z
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [kernelPow_one]

/-- Linearity of `stepDist` in the initial distribution:
    `(stepDist mc p t) z = ∑ x, p x * kernelPow mc t x z`. -/
lemma stepDist_eq_sum_kernelPow (mc : MarkovChain A) (p : A → ℝ) (t : ℕ) (z : A) :
    stepDist mc p t z = ∑ x : A, p x * kernelPow mc t x z := by
  induction t generalizing z with
  | zero =>
    change p z = ∑ x : A, p x * (if z = x then 1 else 0)
    simp
  | succ t ih =>
    change ∑ y : A, stepDist mc p t y * mc.trans y z =
      ∑ x : A, p x * ∑ y : A, kernelPow mc t x y * mc.trans y z
    simp_rw [ih, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    ring

/-- A stationary distribution `π` for `mc`: `IsProb π` and `pushStep mc π = π`. -/
structure IsStationary (mc : MarkovChain A) (π : A → ℝ) : Prop where
  prob : IsProb π
  inv : pushStep mc π = π

omit [DecidableEq A] in
lemma stepDist_of_stationary (mc : MarkovChain A) {π : A → ℝ} (hπ : IsStationary mc π) (t : ℕ) :
    stepDist mc π t = π := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change pushStep mc (stepDist mc π t) = π
    rw [ih, hπ.inv]

/-- `k`-step Doeblin minorization condition: `P^k(x, z) ≥ α * ν(z)` for all `x, z ∈ A`. -/
structure DoeblinMinorization (mc : MarkovChain A) (k : ℕ) (α : ℝ) (ν : A → ℝ) : Prop where
  k_pos : 1 ≤ k
  α_nonneg : 0 ≤ α
  α_le_one : α ≤ 1
  ν_prob : IsProb ν
  lower_bound : ∀ x z : A, α * ν z ≤ kernelPow mc k x z

/-- One-block Doeblin contraction: if `P^k(x, ·) ≥ α ν`, then
    `TV(p P^k, q P^k) ≤ (1 - α) TV(p, q)` for all probability distributions `p, q`. -/
theorem tv_stepDist_doeblin_step (mc : MarkovChain A) {k : ℕ} {α : ℝ} {ν : A → ℝ}
    (hd : DoeblinMinorization mc k α ν) {p q : A → ℝ} (hp : IsProb p) (hq : IsProb q) :
    tv (stepDist mc p k) (stepDist mc q k) ≤ (1 - α) * tv p q := by
  let R : A → A → ℝ := fun x z => kernelPow mc k x z - α * ν z
  have hR_nonneg : ∀ x z : A, 0 ≤ R x z := fun x z =>
    sub_nonneg.mpr (hd.lower_bound x z)
  have hR_sum : ∀ x : A, ∑ z : A, R x z = 1 - α := by
    intro x
    dsimp [R]
    rw [Finset.sum_sub_distrib, sum_kernelPow, ← Finset.mul_sum, hd.ν_prob.sum_eq_one, mul_one]
  have hdiff : ∀ z : A,
      stepDist mc p k z - stepDist mc q k z = ∑ x : A, (p x - q x) * R x z := by
    intro z
    rw [stepDist_eq_sum_kernelPow, stepDist_eq_sum_kernelPow, ← Finset.sum_sub_distrib]
    have hsplit : ∀ x : A,
        p x * kernelPow mc k x z - q x * kernelPow mc k x z =
          (p x - q x) * R x z + (p x - q x) * (α * ν z) := by
      intro x; dsimp [R]; ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
        hp.sum_eq_one, hq.sum_eq_one, sub_self, zero_mul, add_zero]
  unfold tv
  rw [← mul_assoc, mul_comm (1 - α) (1 / 2 : ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    ∑ z : A, |stepDist mc p k z - stepDist mc q k z|
      = ∑ z : A, |∑ x : A, (p x - q x) * R x z| :=
          Finset.sum_congr rfl (fun z _ => by rw [hdiff z])
    _ ≤ ∑ z : A, ∑ x : A, |(p x - q x) * R x z| :=
          Finset.sum_le_sum (fun z _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ z : A, ∑ x : A, |p x - q x| * R x z := by
          refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun x _ => ?_))
          rw [abs_mul, abs_of_nonneg (hR_nonneg x z)]
    _ = ∑ x : A, ∑ z : A, |p x - q x| * R x z := Finset.sum_comm
    _ = ∑ x : A, |p x - q x| * (1 - α) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [← Finset.mul_sum, hR_sum x]
    _ = (1 - α) * ∑ x : A, |p x - q x| := by
          rw [← Finset.sum_mul, mul_comm]

/-- Iterated Doeblin contraction over `n` blocks of length `k`. -/
theorem tv_stepDist_doeblin_mul (mc : MarkovChain A) {k : ℕ} {α : ℝ} {ν : A → ℝ}
    (hd : DoeblinMinorization mc k α ν) {p q : A → ℝ} (hp : IsProb p) (hq : IsProb q) (n : ℕ) :
    tv (stepDist mc p (k * n)) (stepDist mc q (k * n)) ≤ (1 - α) ^ n * tv p q := by
  induction n with
  | zero => simp [stepDist]
  | succ n ih =>
    have hmul : k * (n + 1) = k * n + k := by ring
    rw [hmul, stepDist_add, stepDist_add, pow_succ', mul_assoc]
    calc
      tv (stepDist mc (stepDist mc p (k * n)) k) (stepDist mc (stepDist mc q (k * n)) k)
        ≤ (1 - α) * tv (stepDist mc p (k * n)) (stepDist mc q (k * n)) :=
          tv_stepDist_doeblin_step mc hd (isProb_stepDist mc hp _) (isProb_stepDist mc hq _)
      _ ≤ (1 - α) * ((1 - α) ^ n * tv p q) :=
          mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hd.α_le_one)

/-- General Doeblin TV mixing bound at any step `t : ℕ`:
    `TV(p P^t, q P^t) ≤ (1 - α)^(t / k) * TV(p, q)`. -/
theorem tv_stepDist_doeblin (mc : MarkovChain A) {k : ℕ} {α : ℝ} {ν : A → ℝ}
    (hd : DoeblinMinorization mc k α ν) {p q : A → ℝ} (hp : IsProb p) (hq : IsProb q) (t : ℕ) :
    tv (stepDist mc p t) (stepDist mc q t) ≤ (1 - α) ^ (t / k) * tv p q := by
  have hdiv : t = k * (t / k) + t % k := (Nat.div_add_mod t k).symm
  conv_lhs => rw [hdiv, stepDist_add, stepDist_add]
  exact le_trans (tv_stepDist_le mc _ _ (t % k)) (tv_stepDist_doeblin_mul mc hd hp hq (t / k))

/-- Uniform Doeblin TV mixing bound: `TV(p P^t, q P^t) ≤ (1 - α)^(t / k)`. -/
theorem tv_stepDist_doeblin_le_pow (mc : MarkovChain A) {k : ℕ} {α : ℝ} {ν : A → ℝ}
    (hd : DoeblinMinorization mc k α ν) {p q : A → ℝ} (hp : IsProb p) (hq : IsProb q) (t : ℕ) :
    tv (stepDist mc p t) (stepDist mc q t) ≤ (1 - α) ^ (t / k) := by
  calc
    tv (stepDist mc p t) (stepDist mc q t)
      ≤ (1 - α) ^ (t / k) * tv p q := tv_stepDist_doeblin mc hd hp hq t
    _ ≤ (1 - α) ^ (t / k) * 1 :=
        mul_le_mul_of_nonneg_left (tv_le_one hp hq) (pow_nonneg (sub_nonneg.mpr hd.α_le_one) _)
    _ = (1 - α) ^ (t / k) := mul_one _

end GeneralMixing

/-! ## 2. Discrete reference chain `Q` on `[1, K + 1]` and its two-step lower bound -/

section DiscreteReferenceChain

/-- Allowed transition `x → y` in the discrete reference chain `Q` on `[1, K + 1]`
    (represented as `Fin (K + 1)` with letter value `i = x.1 + 1`, `j = y.1 + 1`):
    `i + j ≥ K`. -/
def refAllowed (K : ℕ) (x y : Fin (K + 1)) : Prop :=
  K ≤ (x.1 + 1) + (y.1 + 1)

instance (K : ℕ) (x y : Fin (K + 1)) : Decidable (refAllowed K x y) :=
  inferInstanceAs (Decidable (K ≤ (x.1 + 1) + (y.1 + 1)))

/-- Exact equivalence with the `optimal.md` Theorem 4 specification:
    `y` is an allowed successor of `x` iff `y.1 + 1 ≥ max 1 (K - (x.1 + 1))`. -/
lemma refAllowed_iff_max (K : ℕ) (x y : Fin (K + 1)) :
    refAllowed K x y ↔ max 1 (K - (x.1 + 1)) ≤ y.1 + 1 := by
  unfold refAllowed
  omega

lemma refAllowed_symm {K : ℕ} {x y : Fin (K + 1)} (h : refAllowed K x y) :
    refAllowed K y x := by
  unfold refAllowed at h ⊢
  omega

/-- Set of allowed successors of `x` in `[1, K + 1]`. -/
def refNeighbors (K : ℕ) (x : Fin (K + 1)) : Finset (Fin (K + 1)) :=
  Finset.univ.filter (fun y => refAllowed K x y)

/-- Number of allowed successors of `x`. -/
def refDeg (K : ℕ) (x : Fin (K + 1)) : ℕ :=
  (refNeighbors K x).card

lemma last_mem_refNeighbors (K : ℕ) (x : Fin (K + 1)) :
    Fin.last K ∈ refNeighbors K x := by
  simp only [refNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, refAllowed, Fin.val_last]
  omega

lemma refNeighbors_nonempty (K : ℕ) (x : Fin (K + 1)) :
    (refNeighbors K x).Nonempty :=
  ⟨Fin.last K, last_mem_refNeighbors K x⟩

lemma refDeg_pos (K : ℕ) (x : Fin (K + 1)) : 0 < refDeg K x :=
  (refNeighbors_nonempty K x).card_pos

lemma refDeg_le (K : ℕ) (x : Fin (K + 1)) : refDeg K x ≤ K + 1 := by
  calc
    refDeg K x ≤ (Finset.univ : Finset (Fin (K + 1))).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = K + 1 := by simp

/-- Exact degree formula: `refDeg K x = min (x.1 + 3) (K + 1)`
    (matching "at most `i + 2` choices after letter `i`" in `optimal.md`, Section 5). -/
lemma refDeg_eq_min (K : ℕ) (x : Fin (K + 1)) :
    refDeg K x = min (x.1 + 3) (K + 1) := by
  unfold refDeg refNeighbors
  have hcard :
      (Finset.univ.filter (fun y : Fin (K + 1) => refAllowed K x y)).card =
      (Finset.Ico (K - (x.1 + 2)) (K + 1)).card := by
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, refAllowed] at hy
      simp only [Finset.mem_Ico]
      omega
    · intro y₁ _ y₂ _ h
      exact Fin.ext h
    · intro b hb
      simp only [Finset.mem_Ico] at hb
      refine ⟨⟨b, hb.2⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, refAllowed]
      omega
  rw [hcard, Nat.card_Ico]
  omega

/-- Uniform transition kernel of the discrete reference chain `Q` on `[1, K + 1]`. -/
noncomputable def refTrans (K : ℕ) (x y : Fin (K + 1)) : ℝ :=
  if refAllowed K x y then (1 : ℝ) / (refDeg K x : ℝ) else 0

/-- Uniform initial distribution on `[1, K + 1]`. -/
noncomputable def refInit (K : ℕ) : Fin (K + 1) → ℝ :=
  fun _ => (1 : ℝ) / ((K + 1 : ℕ) : ℝ)

lemma isProb_refInit (K : ℕ) : IsProb (refInit K) where
  nonneg _ := by unfold refInit; positivity
  sum_eq_one := by
    unfold refInit
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : ((K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hpos]

lemma isProb_refTrans (K : ℕ) (x : Fin (K + 1)) : IsProb (refTrans K x) where
  nonneg y := by
    unfold refTrans
    split_ifs
    · positivity
    · exact le_rfl
  sum_eq_one := by
    unfold refTrans
    rw [← Finset.sum_filter]
    change ∑ _y ∈ refNeighbors K x, (1 : ℝ) / (refDeg K x : ℝ) = 1
    rw [Finset.sum_const, nsmul_eq_mul]
    change (refDeg K x : ℝ) * ((1 : ℝ) / (refDeg K x : ℝ)) = 1
    have hpos : (refDeg K x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (refDeg_pos K x).ne'
    field_simp [hpos]

/-- The discrete reference Markov chain `Q` on `[1, K + 1]` from `optimal.md`, Section 5 & Theorem 4. -/
noncomputable def refChain (K : ℕ) : MarkovChain (Fin (K + 1)) where
  init := refInit K
  trans := refTrans K
  init_prob := isProb_refInit K
  trans_prob := isProb_refTrans K

/-- Normalizing constant `Z_K = ∑_{x} deg(x)` for the stationary distribution of `refChain K`. -/
def refTotalDeg (K : ℕ) : ℕ :=
  ∑ x : Fin (K + 1), refDeg K x

lemma refTotalDeg_pos (K : ℕ) : 0 < refTotalDeg K := by
  unfold refTotalDeg
  exact Finset.sum_pos (fun x _ => refDeg_pos K x) Finset.univ_nonempty

/-- Exact stationary distribution `π_K(x) = refDeg K x / refTotalDeg K` of `refChain K`. -/
noncomputable def refStationary (K : ℕ) (x : Fin (K + 1)) : ℝ :=
  (refDeg K x : ℝ) / (refTotalDeg K : ℝ)

lemma isProb_refStationary (K : ℕ) : IsProb (refStationary K) where
  nonneg x := by unfold refStationary; positivity
  sum_eq_one := by
    unfold refStationary
    rw [← Finset.sum_div]
    have hsum : (∑ x : Fin (K + 1), (refDeg K x : ℝ)) = (refTotalDeg K : ℝ) := by
      unfold refTotalDeg
      push_cast
      rfl
    rw [hsum, div_self (Nat.cast_ne_zero.mpr (refTotalDeg_pos K).ne')]

/-- Detailed balance (reversibility) of `refChain K` with respect to `refStationary K`. -/
lemma refChain_detailed_balance (K : ℕ) (x y : Fin (K + 1)) :
    refStationary K x * (refChain K).trans x y =
      refStationary K y * (refChain K).trans y x := by
  change refStationary K x * refTrans K x y = refStationary K y * refTrans K y x
  unfold refStationary refTrans
  by_cases h : refAllowed K x y
  · have h' : refAllowed K y x := refAllowed_symm h
    rw [if_pos h, if_pos h']
    have hx : (refDeg K x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (refDeg_pos K x).ne'
    have hy : (refDeg K y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (refDeg_pos K y).ne'
    have hZ : (refTotalDeg K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (refTotalDeg_pos K).ne'
    field_simp [hx, hy, hZ]
    ring
  · have h' : ¬ refAllowed K y x := fun hyx => h (refAllowed_symm hyx)
    rw [if_neg h, if_neg h', mul_zero, mul_zero]

/-- `refStationary K` is stationary for `refChain K`. -/
theorem isStationary_refStationary (K : ℕ) :
    IsStationary (refChain K) (refStationary K) where
  prob := isProb_refStationary K
  inv := by
    funext y
    unfold pushStep
    have hrew : ∀ x : Fin (K + 1),
        refStationary K x * (refChain K).trans x y =
          refStationary K y * (refChain K).trans y x :=
      fun x => refChain_detailed_balance K x y
    simp_rw [hrew]
    rw [← Finset.mul_sum, ((refChain K).trans_prob y).sum_eq_one, mul_one]

/-- Upper-half subset `H = {y ∈ Fin (K + 1) | 2 * (y.1 + 1) ≥ K}` (i.e. `j ≥ ⌈K / 2⌉`). -/
def upperHalf (K : ℕ) : Finset (Fin (K + 1)) :=
  Finset.univ.filter (fun y => K ≤ 2 * (y.1 + 1))

/-- `Fin.rev` maps `(upperHalf K)ᶜ` injectively into `upperHalf K`, hence `2 * |H| ≥ K + 1`. -/
lemma two_mul_card_upperHalf_ge (K : ℕ) :
    K + 1 ≤ 2 * (upperHalf K).card := by
  have hle : (upperHalf K)ᶜ.card ≤ (upperHalf K).card := by
    refine Finset.card_le_card_of_injOn Fin.rev ?_ ?_
    · intro y hy
      simp only [Finset.mem_compl, upperHalf, Finset.mem_filter, Finset.mem_univ, true_and,
        not_le] at hy
      simp only [Finset.mem_coe, upperHalf, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.val_rev]
      omega
    · intro y₁ _ y₂ _ h
      exact Fin.rev_injective h
  have hsum : (upperHalf K).card + (upperHalf K)ᶜ.card = K + 1 := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  omega

lemma upperHalf_nonempty (K : ℕ) : (upperHalf K).Nonempty := by
  have hpos : 0 < (upperHalf K).card := by
    have := two_mul_card_upperHalf_ge K
    omega
  exact Finset.card_pos.mp hpos

lemma refAllowed_of_mem_upperHalf {K : ℕ} {y z : Fin (K + 1)}
    (hy : y ∈ upperHalf K) (hz : z ∈ upperHalf K) :
    refAllowed K y z := by
  simp only [upperHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hy hz
  unfold refAllowed
  omega

/-- Uniform distribution on `upperHalf K`, used as the common minorizing measure `ν`. -/
noncomputable def upperHalfUnif (K : ℕ) (z : Fin (K + 1)) : ℝ :=
  if z ∈ upperHalf K then (1 : ℝ) / ((upperHalf K).card : ℝ) else 0

lemma isProb_upperHalfUnif (K : ℕ) : IsProb (upperHalfUnif K) where
  nonneg z := by
    unfold upperHalfUnif
    split_ifs
    · positivity
    · exact le_rfl
  sum_eq_one := by
    unfold upperHalfUnif
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hpos : ((upperHalf K).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (upperHalf_nonempty K).card_pos.ne'
    field_simp [hpos]

/-- From any state `x`, one step of `refChain K` lands in `upperHalf K` with probability
    at least `|upperHalf K| / (K + 1)` (which is `≥ 1 / 2`). -/
lemma refChain_step_upperHalf_ge (K : ℕ) (x : Fin (K + 1)) :
    ((upperHalf K).card : ℝ) / ((K + 1 : ℕ) : ℝ) ≤
      ∑ y ∈ upperHalf K, (refChain K).trans x y := by
  by_cases hsub : refNeighbors K x ⊆ upperHalf K
  · -- Every allowed successor of `x` is already in `upperHalf K`, so the sum equals `1`.
    have hsum1 : ∑ y ∈ upperHalf K, (refChain K).trans x y = 1 := by
      rw [← ((refChain K).trans_prob x).sum_eq_one]
      refine Finset.sum_subset (Finset.subset_univ _) (fun y _ hy => ?_)
      have hnot : ¬ refAllowed K x y := by
        intro hall
        exact hy (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hall⟩))
      change refTrans K x y = 0
      simp [refTrans, hnot]
    rw [hsum1]
    have hcard_le : ((upperHalf K).card : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show (upperHalf K).card ≤ K + 1 by
        calc (upperHalf K).card ≤ (Finset.univ : Finset (Fin (K + 1))).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = K + 1 := by simp)
    exact (div_le_one (by positivity)).mpr hcard_le
  · -- Some allowed successor `y₀` lies outside `upperHalf K`, so every `y ∈ upperHalf K` is allowed.
    obtain ⟨y₀, hy₀_mem, hy₀_not⟩ := Finset.not_subset.mp hsub
    simp only [refNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, refAllowed] at hy₀_mem
    simp only [upperHalf, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hy₀_not
    have hterm : ∀ y ∈ upperHalf K,
        (1 : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ (refChain K).trans x y := by
      intro y hy
      simp only [upperHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hall : refAllowed K x y := by unfold refAllowed; omega
      change (1 : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ refTrans K x y
      rw [refTrans, if_pos hall]
      have hdeg_pos : (0 : ℝ) < (refDeg K x : ℝ) := Nat.cast_pos.mpr (refDeg_pos K x)
      have hdeg_le : (refDeg K x : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (refDeg_le K x)
      exact one_div_le_one_div_of_le hdeg_pos hdeg_le
    calc
      ((upperHalf K).card : ℝ) / ((K + 1 : ℕ) : ℝ)
        = ∑ _y ∈ upperHalf K, (1 : ℝ) / ((K + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ y ∈ upperHalf K, (refChain K).trans x y := Finset.sum_le_sum hterm

/-- **Two-step common lower bound** for the discrete reference chain `Q = refChain K`:
    for every `K : ℕ` and all `x, z ∈ Fin (K + 1)`,
    `Q²(x, z) ≥ (1 / 4) * upperHalfUnif K z`. -/
theorem refChain_two_step_lower_bound (K : ℕ) (x z : Fin (K + 1)) :
    (1 / 4 : ℝ) * upperHalfUnif K z ≤ kernelPow (refChain K) 2 x z := by
  by_cases hz : z ∈ upperHalf K
  · rw [kernelPow_two]
    have hstep2 : ∀ y ∈ upperHalf K,
        (refChain K).trans x y * ((1 : ℝ) / ((K + 1 : ℕ) : ℝ)) ≤
          (refChain K).trans x y * (refChain K).trans y z := by
      intro y hy
      apply mul_le_mul_of_nonneg_left _ (((refChain K).trans_prob x).nonneg y)
      have hall : refAllowed K y z := refAllowed_of_mem_upperHalf hy hz
      change (1 : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ refTrans K y z
      rw [refTrans, if_pos hall]
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (refDeg_pos K y))
        (Nat.cast_le.mpr (refDeg_le K y))
    have hsub_sum :
        ∑ y ∈ upperHalf K, (refChain K).trans x y * (refChain K).trans y z ≤
          ∑ y : Fin (K + 1), (refChain K).trans x y * (refChain K).trans y z :=
      Finset.sum_le_univ_sum_of_nonneg (fun y =>
        mul_nonneg (((refChain K).trans_prob x).nonneg y) (((refChain K).trans_prob y).nonneg z))
    have hH_pos : (0 : ℝ) < ((upperHalf K).card : ℝ) :=
      Nat.cast_pos.mpr (upperHalf_nonempty K).card_pos
    have hK_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    have hhalf : ((K + 1 : ℕ) : ℝ) ≤ 2 * ((upperHalf K).card : ℝ) := by
      exact_mod_cast two_mul_card_upperHalf_ge K
    have hquad : (1 / 4 : ℝ) * ((1 : ℝ) / ((upperHalf K).card : ℝ)) ≤
        ((upperHalf K).card : ℝ) / ((K + 1 : ℕ) : ℝ) * ((1 : ℝ) / ((K + 1 : ℕ) : ℝ)) := by
      have hsq : ((K + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((upperHalf K).card : ℝ) ^ 2 := by nlinarith
      rw [show (1 / 4 : ℝ) * ((1 : ℝ) / ((upperHalf K).card : ℝ)) =
            1 / (4 * ((upperHalf K).card : ℝ)) by ring,
          show ((upperHalf K).card : ℝ) / ((K + 1 : ℕ) : ℝ) * ((1 : ℝ) / ((K + 1 : ℕ) : ℝ)) =
            ((upperHalf K).card : ℝ) / (((K + 1 : ℕ) : ℝ) ^ 2) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc
      (1 / 4 : ℝ) * upperHalfUnif K z
        = (1 / 4 : ℝ) * ((1 : ℝ) / ((upperHalf K).card : ℝ)) := by
            simp [upperHalfUnif, hz]
      _ ≤ ((upperHalf K).card : ℝ) / ((K + 1 : ℕ) : ℝ) * ((1 : ℝ) / ((K + 1 : ℕ) : ℝ)) :=
            hquad
      _ ≤ (∑ y ∈ upperHalf K, (refChain K).trans x y) * ((1 : ℝ) / ((K + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (refChain_step_upperHalf_ge K x) (by positivity)
      _ = ∑ y ∈ upperHalf K, (refChain K).trans x y * ((1 : ℝ) / ((K + 1 : ℕ) : ℝ)) :=
            Finset.sum_mul _ _ _
      _ ≤ ∑ y ∈ upperHalf K, (refChain K).trans x y * (refChain K).trans y z :=
            Finset.sum_le_sum hstep2
      _ ≤ ∑ y : Fin (K + 1), (refChain K).trans x y * (refChain K).trans y z := hsub_sum
  · simp only [upperHalfUnif, if_neg hz, mul_zero]
    exact kernelPow_nonneg (refChain K) 2 x z

/-- `refChain K` satisfies a 2-step Doeblin minorization with absolute constant `α = 1 / 4`. -/
theorem refChain_doeblin (K : ℕ) :
    DoeblinMinorization (refChain K) 2 (1 / 4) (upperHalfUnif K) where
  k_pos := by omega
  α_nonneg := by norm_num
  α_le_one := by norm_num
  ν_prob := isProb_upperHalfUnif K
  lower_bound := refChain_two_step_lower_bound K

/-- **Mixing TV contraction for `refChain K`**:
    `TV(p Q^t, q Q^t) ≤ (3 / 4)^(t / 2) * TV(p, q)`. -/
theorem refChain_tv_mixing (K : ℕ) {p q : Fin (K + 1) → ℝ} (hp : IsProb p) (hq : IsProb q)
    (t : ℕ) :
    tv (stepDist (refChain K) p t) (stepDist (refChain K) q t) ≤
      (3 / 4 : ℝ) ^ (t / 2) * tv p q := by
  have h := tv_stepDist_doeblin (refChain K) (refChain_doeblin K) hp hq t
  norm_num at h
  exact h

/-- Uniform mixing TV bound for `refChain K`:
    `TV(p Q^t, q Q^t) ≤ (3 / 4)^(t / 2)`. -/
theorem refChain_tv_mixing_le (K : ℕ) {p q : Fin (K + 1) → ℝ} (hp : IsProb p) (hq : IsProb q)
    (t : ℕ) :
    tv (stepDist (refChain K) p t) (stepDist (refChain K) q t) ≤ (3 / 4 : ℝ) ^ (t / 2) := by
  have h := tv_stepDist_doeblin_le_pow (refChain K) (refChain_doeblin K) hp hq t
  norm_num at h
  exact h

/-- Explicit exponential form of the mixing bound:
    `(3 / 4)^(t / 2) ≤ (4 / 3) * exp(-(log(4 / 3) / 2) * t)`. -/
lemma three_quarters_pow_le_exp (t : ℕ) :
    (3 / 4 : ℝ) ^ (t / 2) ≤ (4 / 3 : ℝ) * Real.exp (-(Real.log (4 / 3) / 2) * (t : ℝ)) := by
  have h34_pos : (0 : ℝ) < 3 / 4 := by norm_num
  have h43_pos : (0 : ℝ) < 4 / 3 := by norm_num
  have hlog_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hpow : (3 / 4 : ℝ) ^ (t / 2) = Real.exp (-((t / 2 : ℕ) : ℝ) * Real.log (4 / 3)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos h34_pos]
    congr 1
    have hinv : (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ := by norm_num
    rw [hinv, Real.log_inv]
    ring
  have hnat : (t : ℝ) ≤ 2 * ((t / 2 : ℕ) : ℝ) + 1 := by
    have hdiv : t ≤ 2 * (t / 2) + 1 := by omega
    exact_mod_cast hdiv
  have hexp_le :
      -((t / 2 : ℕ) : ℝ) * Real.log (4 / 3) ≤
        Real.log (4 / 3) + (-(Real.log (4 / 3) / 2) * (t : ℝ)) := by
    nlinarith
  calc
    (3 / 4 : ℝ) ^ (t / 2)
      = Real.exp (-((t / 2 : ℕ) : ℝ) * Real.log (4 / 3)) := hpow
    _ ≤ Real.exp (Real.log (4 / 3) + (-(Real.log (4 / 3) / 2) * (t : ℝ))) :=
        Real.exp_le_exp.mpr hexp_le
    _ = Real.exp (Real.log (4 / 3)) * Real.exp (-(Real.log (4 / 3) / 2) * (t : ℝ)) :=
        Real.exp_add _ _
    _ = (4 / 3 : ℝ) * Real.exp (-(Real.log (4 / 3) / 2) * (t : ℝ)) := by
        rw [Real.exp_log h43_pos]

/-- Exponential mixing TV bound for `refChain K`:
    `TV(p Q^t, q Q^t) ≤ (4 / 3) * exp(-(log(4 / 3) / 2) * t)`. -/
theorem refChain_tv_mixing_exp (K : ℕ) {p q : Fin (K + 1) → ℝ} (hp : IsProb p) (hq : IsProb q)
    (t : ℕ) :
    tv (stepDist (refChain K) p t) (stepDist (refChain K) q t) ≤
      (4 / 3 : ℝ) * Real.exp (-(Real.log (4 / 3) / 2) * (t : ℝ)) :=
  le_trans (refChain_tv_mixing_le K hp hq t) (three_quarters_pow_le_exp t)

/-- Mixing to the exact stationary distribution `refStationary K`. -/
theorem refChain_tv_to_stationary (K : ℕ) {p : Fin (K + 1) → ℝ} (hp : IsProb p) (t : ℕ) :
    tv (stepDist (refChain K) p t) (refStationary K) ≤ (3 / 4 : ℝ) ^ (t / 2) := by
  have hstat := isStationary_refStationary K
  simpa [stepDist_of_stationary (refChain K) hstat t] using
    refChain_tv_mixing_le K hp hstat.prob t

end DiscreteReferenceChain

/-! ## 3. Trajectory window TV and direct interface with `WindowTV.lean` -/

section TrajectoryWindowTV

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Law of a length-`r` trajectory of `mc` whose initial letter is drawn from `p : A → ℝ`. -/
def markovPathFromDist (mc : MarkovChain A) (p : A → ℝ) : (r : ℕ) → (Fin r → A) → ℝ
  | 0, _ => 1
  | r + 1, w => p (w 0) * markovRunFrom mc (w 0) r (Fin.tail w)

omit [DecidableEq A] in
lemma isProb_markovPathFromDist (mc : MarkovChain A) {p : A → ℝ} (hp : IsProb p) (r : ℕ) :
    IsProb (markovPathFromDist mc p r) := by
  cases r with
  | zero =>
    refine ⟨fun _ => zero_le_one, ?_⟩
    rw [Fintype.sum_unique]; rfl
  | succ r =>
    refine ⟨fun w => mul_nonneg (hp.nonneg (w 0))
      ((isProb_markovRunFrom mc (w 0) r).nonneg (Fin.tail w)), ?_⟩
    let e : (Fin (r + 1) → A) ≃ A × (Fin r → A) :=
      { toFun := fun w => (w 0, Fin.tail w)
        invFun := fun q => Fin.cons q.1 q.2
        left_inv := fun w => by
          funext t
          refine Fin.cases ?_ (fun i => ?_) t
          · simp [Fin.cons_zero]
          · simp [Fin.cons_succ, Fin.tail]
        right_inv := fun q => by
          ext t
          · simp [Fin.cons_zero]
          · simp [Fin.tail, Fin.cons_succ] }
    refine (Fintype.sum_equiv e
      (fun w => markovPathFromDist mc p (r + 1) w)
      (fun q : A × (Fin r → A) => p q.1 * markovRunFrom mc q.1 r q.2)
      (fun _ => rfl)).trans ?_
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : A, ∑ v : Fin r → A, p a * markovRunFrom mc a r v = p a := by
      intro a
      rw [← Finset.mul_sum, (isProb_markovRunFrom mc a r).sum_eq_one, mul_one]
    simp_rw [hinner]
    exact hp.sum_eq_one

omit [DecidableEq A] in
/-- Exact TV identity for trajectories of length `r + 1` starting from initial laws `p` and `q`. -/
lemma tv_markovPathFromDist_succ (mc : MarkovChain A) (p q : A → ℝ) (r : ℕ) :
    tv (markovPathFromDist mc p (r + 1)) (markovPathFromDist mc q (r + 1)) = tv p q := by
  unfold tv
  congr 1
  let e : (Fin (r + 1) → A) ≃ A × (Fin r → A) :=
    { toFun := fun w => (w 0, Fin.tail w)
      invFun := fun x => Fin.cons x.1 x.2
      left_inv := fun w => by
        funext t
        refine Fin.cases ?_ (fun i => ?_) t
        · simp [Fin.cons_zero]
        · simp [Fin.cons_succ, Fin.tail]
      right_inv := fun x => by
        ext t
        · simp [Fin.cons_zero]
        · simp [Fin.tail, Fin.cons_succ] }
  refine (Fintype.sum_equiv e
    (fun w => |markovPathFromDist mc p (r + 1) w - markovPathFromDist mc q (r + 1) w|)
    (fun x : A × (Fin r → A) =>
      |p x.1 * markovRunFrom mc x.1 r x.2 - q x.1 * markovRunFrom mc x.1 r x.2|)
    (fun _ => rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have hterm : ∀ v : Fin r → A,
      |p a * markovRunFrom mc a r v - q a * markovRunFrom mc a r v| =
        |p a - q a| * markovRunFrom mc a r v := by
    intro v
    rw [← sub_mul, abs_mul, abs_of_nonneg ((isProb_markovRunFrom mc a r).nonneg v)]
  simp_rw [hterm]
  rw [← Finset.mul_sum, (isProb_markovRunFrom mc a r).sum_eq_one, mul_one]

omit [DecidableEq A] in
/-- TV bound for trajectories of any length `r : ℕ` starting from initial laws `p` and `q`. -/
lemma tv_markovPathFromDist_le (mc : MarkovChain A) (p q : A → ℝ) (r : ℕ) :
    tv (markovPathFromDist mc p r) (markovPathFromDist mc q r) ≤ tv p q := by
  cases r with
  | zero =>
    have h0 : tv (markovPathFromDist mc p 0) (markovPathFromDist mc q 0) = 0 := by
      unfold tv markovPathFromDist
      simp
    rw [h0]
    exact tv_nonneg p q
  | succ r =>
    rw [tv_markovPathFromDist_succ]

/-- Law of a fresh `L`-step run of `mc` restarted from a random state drawn from `p : A → ℝ`. -/
def markovRunFromDist (mc : MarkovChain A) (p : A → ℝ) (L : ℕ) (w : Fin L → A) : ℝ :=
  ∑ x : A, p x * markovRunFrom mc x L w

omit [DecidableEq A] in
lemma isProb_markovRunFromDist (mc : MarkovChain A) {p : A → ℝ} (hp : IsProb p) (L : ℕ) :
    IsProb (markovRunFromDist mc p L) where
  nonneg w := Finset.sum_nonneg (fun x _ =>
    mul_nonneg (hp.nonneg x) ((isProb_markovRunFrom mc x L).nonneg w))
  sum_eq_one := by
    unfold markovRunFromDist
    rw [Finset.sum_comm]
    have hinner : ∀ x : A, ∑ w : Fin L → A, p x * markovRunFrom mc x L w = p x := by
      intro x
      rw [← Finset.mul_sum, (isProb_markovRunFrom mc x L).sum_eq_one, mul_one]
    simp_rw [hinner]
    exact hp.sum_eq_one

omit [DecidableEq A] in
/-- Helper: `markovRunFrom` evaluated on `Fin.snoc u b`. -/
lemma markovRunFrom_snoc (mc : MarkovChain A) (start : A) (gap : ℕ) (u : Fin gap → A) (b : A) :
    markovRunFrom mc start (gap + 1) (Fin.snoc u b) =
      markovRunFrom mc start gap u *
        mc.trans (if h : gap = 0 then start else u ⟨gap - 1, by omega⟩) b := by
  have happ : Fin.snoc u b = Fin.append u (fun _ : Fin 1 => b) := by
    funext t
    refine Fin.lastCases ?_ (fun i => ?_) t
    · rw [Fin.snoc_last]
      have : Fin.last gap = Fin.natAdd gap 0 := by ext; simp
      rw [this, Fin.append_right]
    · rw [Fin.snoc_castSucc]
      have : i.castSucc = Fin.castAdd 1 i := by ext; simp
      rw [this, Fin.append_left]
  rw [happ, markovRunFrom_append]
  simp [markovRunFrom]

/-- Marginal law of the `(gap + 1)`-th step after `start` is `stepDist mc (dirac start) (gap + 1)`. -/
lemma sum_markovRunFrom_trans (mc : MarkovChain A) (start : A) (gap : ℕ) (a : A) :
    ∑ u : Fin gap → A,
      markovRunFrom mc start gap u *
        mc.trans (if h : gap = 0 then start else u ⟨gap - 1, by omega⟩) a =
      stepDist mc (dirac start) (gap + 1) a := by
  induction gap generalizing a with
  | zero =>
    rw [Fintype.sum_unique]
    change 1 * mc.trans start a = kernelPow mc 1 start a
    rw [one_mul, kernelPow_one]
  | succ gap ih =>
    let e : (Fin (gap + 1) → A) ≃ (Fin gap → A) × A := snocEquiv gap
    have hrew :
        ∑ u : Fin (gap + 1) → A,
          markovRunFrom mc start (gap + 1) u *
            mc.trans (if h : gap + 1 = 0 then start else u ⟨gap + 1 - 1, by omega⟩) a =
        ∑ p : (Fin gap → A) × A,
          (markovRunFrom mc start gap p.1 *
            mc.trans (if h : gap = 0 then start else p.1 ⟨gap - 1, by omega⟩) p.2) *
          mc.trans p.2 a := by
      refine Fintype.sum_equiv e _ _ (fun u => ?_)
      have hsnoc : Fin.snoc (e u).1 (e u).2 = u := e.left_inv u
      have hlast : u ⟨gap + 1 - 1, by omega⟩ = (e u).2 := rfl
      simp only [Nat.add_eq_zero, one_ne_zero, and_false, ↓reduceDIte, hlast]
      have h1 : markovRunFrom mc start (gap + 1) u =
          markovRunFrom mc start gap (e u).1 *
            mc.trans (if h : gap = 0 then start else (e u).1 ⟨gap - 1, by omega⟩) (e u).2 := by
        conv_lhs => rw [← hsnoc]
        exact markovRunFrom_snoc mc start gap (e u).1 (e u).2
      rw [h1]
    rw [hrew, Fintype.sum_prod_type, Finset.sum_comm]
    change ∑ b : A, ∑ u : Fin gap → A,
        (markovRunFrom mc start gap u *
          mc.trans (if h : gap = 0 then start else u ⟨gap - 1, by omega⟩) b) *
        mc.trans b a =
      ∑ b : A, stepDist mc (dirac start) (gap + 1) b * mc.trans b a
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [← Finset.sum_mul, ih b]

/-- Key bridge lemma: projecting a fresh `(gap + r)`-step run of `mc` from `start` onto its last
    `r` letters via `WindowTV.lastR gap r` produces `markovPathFromDist mc (stepDist mc (dirac start) (gap + 1)) r`. -/
theorem pushforward_lastR_markovRunFrom (mc : MarkovChain A) (start : A) (gap r : ℕ) :
    pushforward (lastR gap r) (markovRunFrom mc start (gap + r)) =
      markovPathFromDist mc (stepDist mc (dirac start) (gap + 1)) r := by
  funext v
  unfold pushforward
  let e : (Fin gap → A) ≃ {w : Fin (gap + r) → A // lastR gap r w = v} :=
    { toFun := fun u => ⟨Fin.append u v, by funext t; exact Fin.append_right u v t⟩
      invFun := fun w => fun t => w.1 (Fin.castAdd r t)
      left_inv := fun u => by funext t; exact Fin.append_left u v t
      right_inv := fun w => by
        ext t
        dsimp only
        refine Fin.addCases (fun i => ?_) (fun j => ?_) t
        · rw [Fin.append_left]
        · rw [Fin.append_right]
          exact (congrFun w.2 j).symm }
  have hsum_eq :
      ∑ w ∈ Finset.univ.filter (fun w : Fin (gap + r) → A => lastR gap r w = v),
        markovRunFrom mc start (gap + r) w =
      ∑ u : Fin gap → A, markovRunFrom mc start (gap + r) (Fin.append u v) := by
    rw [Finset.sum_subtype
      (p := fun w : Fin (gap + r) → A => lastR gap r w = v)
      (Finset.univ.filter (fun w : Fin (gap + r) → A => lastR gap r w = v))
      (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
    exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
  rw [hsum_eq]
  simp_rw [markovRunFrom_append]
  cases r with
  | zero =>
    simp only [markovRunFrom, mul_one, markovPathFromDist]
    exact (isProb_markovRunFrom mc start gap).sum_eq_one
  | succ r =>
    simp only [markovRunFrom, markovPathFromDist]
    have hfactor : ∀ u : Fin gap → A,
        markovRunFrom mc start gap u *
          (mc.trans (if h : gap = 0 then start else u ⟨gap - 1, by omega⟩) (v 0) *
            markovRunFrom mc (v 0) r (Fin.tail v)) =
        (markovRunFrom mc start gap u *
          mc.trans (if h : gap = 0 then start else u ⟨gap - 1, by omega⟩) (v 0)) *
          markovRunFrom mc (v 0) r (Fin.tail v) := fun _ => by ring
    simp_rw [hfactor]
    rw [← Finset.sum_mul, sum_markovRunFrom_trans]

/-- Same bridge lemma for a run started from an initial probability distribution `p : A → ℝ`. -/
theorem pushforward_lastR_markovRunFromDist (mc : MarkovChain A) {p : A → ℝ} (hp : IsProb p)
    (gap r : ℕ) :
    pushforward (lastR gap r) (markovRunFromDist mc p (gap + r)) =
      markovPathFromDist mc (stepDist mc p (gap + 1)) r := by
  funext v
  unfold pushforward markovRunFromDist
  rw [Finset.sum_comm]
  have hinner : ∀ x : A,
      ∑ w ∈ Finset.univ.filter (fun w : Fin (gap + r) → A => lastR gap r w = v),
        p x * markovRunFrom mc x (gap + r) w =
      p x * markovPathFromDist mc (stepDist mc (dirac x) (gap + 1)) r v := by
    intro x
    rw [← Finset.mul_sum]
    congr 1
    exact congrFun (pushforward_lastR_markovRunFrom mc x gap r) v
  simp_rw [hinner]
  cases r with
  | zero =>
    simp only [markovPathFromDist, mul_one]
    exact hp.sum_eq_one
  | succ r =>
    simp only [markovPathFromDist]
    have hmul : ∀ x : A,
        p x * (stepDist mc (dirac x) (gap + 1) (v 0) * markovRunFrom mc (v 0) r (Fin.tail v)) =
        (p x * kernelPow mc (gap + 1) x (v 0)) * markovRunFrom mc (v 0) r (Fin.tail v) := by
      intro x; unfold kernelPow; ring
    simp_rw [hmul]
    rw [← Finset.sum_mul, ← stepDist_eq_sum_kernelPow]

/-- Trajectory window TV mixing bound under Doeblin minorization:
    comparing the last `r` letters of a `(gap + r)`-step run from `start` against the last `r`
    letters of a `(gap + r)`-step run from any initial distribution `ρ`. -/
theorem tv_window_markovRunFrom_le_doeblin (mc : MarkovChain A) {k : ℕ} {α : ℝ} {ν : A → ℝ}
    (hd : DoeblinMinorization mc k α ν) {ρ : A → ℝ} (hρ : IsProb ρ)
    (start : A) (gap r : ℕ) :
    tv (pushforward (lastR gap r) (markovRunFrom mc start (gap + r)))
       (markovPathFromDist mc (stepDist mc ρ (gap + 1)) r) ≤
      (1 - α) ^ ((gap + 1) / k) := by
  rw [pushforward_lastR_markovRunFrom]
  exact le_trans (tv_markovPathFromDist_le mc _ _ r)
    (tv_stepDist_doeblin_le_pow mc hd (isProb_dirac start) hρ (gap + 1))

/-- Stationary trajectory window TV mixing bound under Doeblin minorization. -/
theorem tv_window_markovRunFrom_stationary_le_doeblin (mc : MarkovChain A) {k : ℕ} {α : ℝ}
    {ν : A → ℝ} (hd : DoeblinMinorization mc k α ν) {π : A → ℝ} (hπ : IsStationary mc π)
    (start : A) (gap r : ℕ) :
    tv (pushforward (lastR gap r) (markovRunFrom mc start (gap + r)))
       (markovPathFromDist mc π r) ≤
      (1 - α) ^ ((gap + 1) / k) := by
  simpa [stepDist_of_stationary mc hπ (gap + 1)] using
    tv_window_markovRunFrom_le_doeblin mc hd hπ.prob start gap r

/-- Trajectory window TV mixing bound for the discrete reference chain `refChain K` against any
    initial distribution `ρ` (e.g., `refStationary K` or the rounded continuous stationary law). -/
theorem refChain_window_tv_le (K : ℕ) {ρ : Fin (K + 1) → ℝ} (hρ : IsProb ρ)
    (start : Fin (K + 1)) (gap r : ℕ) :
    tv (pushforward (lastR gap r) (markovRunFrom (refChain K) start (gap + r)))
       (markovPathFromDist (refChain K) (stepDist (refChain K) ρ (gap + 1)) r) ≤
      (3 / 4 : ℝ) ^ ((gap + 1) / 2) := by
  have h := tv_window_markovRunFrom_le_doeblin (refChain K) (refChain_doeblin K) hρ start gap r
  norm_num at h
  exact h

/-- Trajectory window TV mixing bound for `refChain K` against its stationary `r`-letter window. -/
theorem refChain_window_tv_stationary_le (K : ℕ) (start : Fin (K + 1)) (gap r : ℕ) :
    tv (pushforward (lastR gap r) (markovRunFrom (refChain K) start (gap + r)))
       (markovPathFromDist (refChain K) (refStationary K) r) ≤
      (3 / 4 : ℝ) ^ ((gap + 1) / 2) := by
  have h := tv_window_markovRunFrom_stationary_le_doeblin (refChain K) (refChain_doeblin K)
    (isStationary_refStationary K) start gap r
  norm_num at h
  exact h

end TrajectoryWindowTV

/-! ## 4. Direct composition with `WindowTV.lean` and Theorem 4 trajectory window TV bounds -/

section WindowTVComposition

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Expected conditional TV error at window start `i`, comparing `μ`'s `r`-letter window
    `X_i, ..., X_{i+r-1}` (conditioned on the prefix `X_0, ..., X_{i-s}` of length `i - s + 1`)
    against a fixed target window distribution `target : (Fin r → A) → ℝ`.
    Returns `1` for invalid starts `i < s` or `i + r > m`, matching `RulerWindowTV.condWindowTV`. -/
noncomputable def condWindowTVToTarget {m : ℕ} (r s : ℕ) (μ : (Fin m → A) → ℝ)
    (target : (Fin r → A) → ℝ) (i : ℕ) : ℝ :=
  if h : s ≤ i ∧ i + r ≤ m ∧ 1 ≤ s then
    let a := i - s + 1
    let gap := s - 1
    have hlen : a + (gap + r) ≤ m := by omega
    ∑ u : Fin a → A,
      prefixDist μ (le_trans (Nat.le_add_right a (gap + r)) hlen) u *
        tv (pushforward (lastR gap r) (condBlock μ hlen u)) target
  else 1

/-- Triangle-inequality comparison between `condWindowTVToTarget` and `RulerWindowTV.condWindowTV`:
    if every restarted `(s - 1 + r)`-step run of `mc` projected to its last `r` letters is within
    `ε` in TV of `target`, then `condWindowTVToTarget ≤ condWindowTV + ε`. -/
lemma condWindowTVToTarget_le_add {m : ℕ} (r s : ℕ) (mc : MarkovChain A) {μ : (Fin m → A) → ℝ}
    (hμ : IsProb μ) (target : (Fin r → A) → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hmix : ∀ start : A,
      tv (pushforward (lastR (s - 1) r) (markovRunFrom mc start ((s - 1) + r))) target ≤ ε)
    (i : ℕ) :
    condWindowTVToTarget r s μ target i ≤ condWindowTV r s mc μ i + ε := by
  unfold condWindowTVToTarget condWindowTV
  split_ifs with h
  · set a := i - s + 1
    set gap := s - 1
    have hlen : a + (gap + r) ≤ m := by omega
    have ha' := le_trans (Nat.le_add_right a (gap + r)) hlen
    have hμa : IsProb (prefixDist μ ha') := hμ.pushforward (prefixOf ha')
    calc
      ∑ u : Fin a → A,
          prefixDist μ ha' u *
            tv (pushforward (lastR gap r) (condBlock μ hlen u)) target
        ≤ ∑ u : Fin a → A,
            prefixDist μ ha' u *
              (tv (pushforward (lastR gap r) (condBlock μ hlen u))
                  (pushforward (lastR gap r)
                    (markovRunFrom mc (u ⟨a - 1, by omega⟩) (gap + r))) + ε) := by
            apply Finset.sum_le_sum
            intro u _
            apply mul_le_mul_of_nonneg_left _ (hμa.nonneg u)
            exact le_trans (tv_triangle _ _ _)
              (add_le_add_left (hmix (u ⟨a - 1, by omega⟩)) _)
      _ = (∑ u : Fin a → A,
            prefixDist μ ha' u *
              tv (pushforward (lastR gap r) (condBlock μ hlen u))
                 (pushforward (lastR gap r)
                   (markovRunFrom mc (u ⟨a - 1, by omega⟩) (gap + r)))) +
          (∑ u : Fin a → A, prefixDist μ ha' u) * ε := by
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ = (∑ u : Fin a → A,
            prefixDist μ ha' u *
              tv (pushforward (lastR gap r) (condBlock μ hlen u))
                 (pushforward (lastR gap r)
                   (markovRunFrom mc (u ⟨a - 1, by omega⟩) (gap + r)))) + ε := by
            rw [hμa.sum_eq_one, one_mul]
  · linarith

/-- Valid-start average conditional window TV bound for a general Doeblin Markov chain `mc`,
    composing `RulerWindowTV.avg_condWindow_tv_markov_le` with Doeblin mixing. -/
theorem avg_condWindowTVToTarget_doeblin_le {m r s k : ℕ} {α : ℝ} {ν ρ : A → ℝ}
    (mc : MarkovChain A) (hd : DoeblinMinorization mc k α ν) (hρ : IsProb ρ)
    {μ : (Fin m → A) → ℝ} (hμ : IsProb μ) (hac : AbsCont μ (markovPathDist mc m))
    (hs : 1 ≤ s) (hsmr : s + r ≤ m) :
    (∑ i ∈ Finset.Icc s (m - r),
      condWindowTVToTarget r s μ (markovPathFromDist mc (stepDist mc ρ s) r) i) /
      ((m - r - s + 1 : ℕ) : ℝ) ≤
      Real.sqrt (((r + s - 1 : ℕ) : ℝ) * kl μ (markovPathDist mc m) /
        (2 * ((m - r - s + 1 : ℕ) : ℝ))) +
      (1 - α) ^ (s / k) := by
  have hcard : (Finset.Icc s (m - r)).card = m - r - s + 1 := by
    rw [Nat.card_Icc]; omega
  have hN_pos : (0 : ℝ) < ((m - r - s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε : 0 ≤ (1 - α) ^ (s / k) := pow_nonneg (sub_nonneg.mpr hd.α_le_one) _
  have hmix : ∀ start : A,
      tv (pushforward (lastR (s - 1) r) (markovRunFrom mc start ((s - 1) + r)))
         (markovPathFromDist mc (stepDist mc ρ s) r) ≤ (1 - α) ^ (s / k) := by
    intro start
    have hs1 : s - 1 + 1 = s := by omega
    simpa [hs1] using tv_window_markovRunFrom_le_doeblin mc hd hρ start (s - 1) r
  have hsum_le :
      ∑ i ∈ Finset.Icc s (m - r),
        condWindowTVToTarget r s μ (markovPathFromDist mc (stepDist mc ρ s) r) i ≤
      (∑ i ∈ Finset.Icc s (m - r), condWindowTV r s mc μ i) +
        ((m - r - s + 1 : ℕ) : ℝ) * (1 - α) ^ (s / k) := by
    calc
      ∑ i ∈ Finset.Icc s (m - r),
          condWindowTVToTarget r s μ (markovPathFromDist mc (stepDist mc ρ s) r) i
        ≤ ∑ i ∈ Finset.Icc s (m - r), (condWindowTV r s mc μ i + (1 - α) ^ (s / k)) :=
            Finset.sum_le_sum (fun i _ => condWindowTVToTarget_le_add r s mc hμ _ hε hmix i)
      _ = (∑ i ∈ Finset.Icc s (m - r), condWindowTV r s mc μ i) +
            ((Finset.Icc s (m - r)).card : ℝ) * (1 - α) ^ (s / k) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = (∑ i ∈ Finset.Icc s (m - r), condWindowTV r s mc μ i) +
            ((m - r - s + 1 : ℕ) : ℝ) * (1 - α) ^ (s / k) := by rw [hcard]
  have hdiv :
      (∑ i ∈ Finset.Icc s (m - r),
        condWindowTVToTarget r s μ (markovPathFromDist mc (stepDist mc ρ s) r) i) /
        ((m - r - s + 1 : ℕ) : ℝ) ≤
      (∑ i ∈ Finset.Icc s (m - r), condWindowTV r s mc μ i) / ((m - r - s + 1 : ℕ) : ℝ) +
        (1 - α) ^ (s / k) := by
    calc
      (∑ i ∈ Finset.Icc s (m - r),
          condWindowTVToTarget r s μ (markovPathFromDist mc (stepDist mc ρ s) r) i) /
          ((m - r - s + 1 : ℕ) : ℝ)
        ≤ ((∑ i ∈ Finset.Icc s (m - r), condWindowTV r s mc μ i) +
            ((m - r - s + 1 : ℕ) : ℝ) * (1 - α) ^ (s / k)) / ((m - r - s + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hsum_le hN_pos.le
      _ = (∑ i ∈ Finset.Icc s (m - r), condWindowTV r s mc μ i) / ((m - r - s + 1 : ℕ) : ℝ) +
            (1 - α) ^ (s / k) := by
            rw [add_div, mul_div_cancel_left₀ _ hN_pos.ne']
  exact le_trans hdiv (add_le_add_right (avg_condWindow_tv_markov_le mc hμ hac hs hsmr) _)

/-- Full random-start average conditional window TV bound for a general Doeblin Markov chain `mc`,
    composing `RulerWindowTV.full_avg_condWindow_tv_markov_le` with Doeblin mixing. -/
theorem full_avg_condWindowTVToTarget_doeblin_le {m r s k : ℕ} {α : ℝ} {ν ρ : A → ℝ}
    (mc : MarkovChain A) (hd : DoeblinMinorization mc k α ν) (hρ : IsProb ρ)
    {μ : (Fin m → A) → ℝ} (hμ : IsProb μ) (hac : AbsCont μ (markovPathDist mc m))
    (hs : 1 ≤ s) (hrm : r ≤ m) :
    (∑ i ∈ Finset.range (m - r + 1),
      condWindowTVToTarget r s μ (markovPathFromDist mc (stepDist mc ρ s) r) i) /
      ((m - r + 1 : ℕ) : ℝ) ≤
      (s : ℝ) / ((m - r + 1 : ℕ) : ℝ) +
        Real.sqrt (((r + s : ℕ) : ℝ) * kl μ (markovPathDist mc m) /
          (2 * ((m - r + 1 : ℕ) : ℝ))) +
        (1 - α) ^ (s / k) := by
  have hN_pos : (0 : ℝ) < ((m - r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε : 0 ≤ (1 - α) ^ (s / k) := pow_nonneg (sub_nonneg.mpr hd.α_le_one) _
  have hmix : ∀ start : A,
      tv (pushforward (lastR (s - 1) r) (markovRunFrom mc start ((s - 1) + r)))
         (markovPathFromDist mc (stepDist mc ρ s) r) ≤ (1 - α) ^ (s / k) := by
    intro start
    have hs1 : s - 1 + 1 = s := by omega
    simpa [hs1] using tv_window_markovRunFrom_le_doeblin mc hd hρ start (s - 1) r
  have hsum_le :
      ∑ i ∈ Finset.range (m - r + 1),
        condWindowTVToTarget r s μ (markovPathFromDist mc (stepDist mc ρ s) r) i ≤
      (∑ i ∈ Finset.range (m - r + 1), condWindowTV r s mc μ i) +
        ((m - r + 1 : ℕ) : ℝ) * (1 - α) ^ (s / k) := by
    calc
      ∑ i ∈ Finset.range (m - r + 1),
          condWindowTVToTarget r s μ (markovPathFromDist mc (stepDist mc ρ s) r) i
        ≤ ∑ i ∈ Finset.range (m - r + 1), (condWindowTV r s mc μ i + (1 - α) ^ (s / k)) :=
            Finset.sum_le_sum (fun i _ => condWindowTVToTarget_le_add r s mc hμ _ hε hmix i)
      _ = (∑ i ∈ Finset.range (m - r + 1), condWindowTV r s mc μ i) +
            ((m - r + 1 : ℕ) : ℝ) * (1 - α) ^ (s / k) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hdiv :
      (∑ i ∈ Finset.range (m - r + 1),
        condWindowTVToTarget r s μ (markovPathFromDist mc (stepDist mc ρ s) r) i) /
        ((m - r + 1 : ℕ) : ℝ) ≤
      (∑ i ∈ Finset.range (m - r + 1), condWindowTV r s mc μ i) / ((m - r + 1 : ℕ) : ℝ) +
        (1 - α) ^ (s / k) := by
    calc
      (∑ i ∈ Finset.range (m - r + 1),
          condWindowTVToTarget r s μ (markovPathFromDist mc (stepDist mc ρ s) r) i) /
          ((m - r + 1 : ℕ) : ℝ)
        ≤ ((∑ i ∈ Finset.range (m - r + 1), condWindowTV r s mc μ i) +
            ((m - r + 1 : ℕ) : ℝ) * (1 - α) ^ (s / k)) / ((m - r + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hsum_le hN_pos.le
      _ = (∑ i ∈ Finset.range (m - r + 1), condWindowTV r s mc μ i) / ((m - r + 1 : ℕ) : ℝ) +
            (1 - α) ^ (s / k) := by
            rw [add_div, mul_div_cancel_left₀ _ hN_pos.ne']
  exact le_trans hdiv (add_le_add_right (full_avg_condWindow_tv_markov_le mc hμ hac hs hrm) _)

/-- **Theorem 4 Discrete Reference Chain Window TV Bound (general initial law `ρ`)**:
    For `Q = refChain K` and any initial distribution `ρ` on `[1, K + 1]` (such as
    `refStationary K` or the rounded continuous stationary law `⌈(K+1) Y_1⌉`),
    the full random-start average conditional window TV between `μ` and the `r`-letter window of
    `Q` started from `ρ` (after `s` mixing steps) is at most
    `s / (m - r + 1) + √((r + s) * D_KL(μ ‖ Q) / (2 * (m - r + 1))) + (3 / 4)^(s / 2)`. -/
theorem theorem4_refChain_full_avg_condWindow_tv_le {K m r s : ℕ}
    {ρ : Fin (K + 1) → ℝ} (hρ : IsProb ρ)
    {μ : (Fin m → Fin (K + 1)) → ℝ} (hμ : IsProb μ)
    (hac : AbsCont μ (markovPathDist (refChain K) m))
    (hs : 1 ≤ s) (hrm : r ≤ m) :
    (∑ i ∈ Finset.range (m - r + 1),
      condWindowTVToTarget r s μ
        (markovPathFromDist (refChain K) (stepDist (refChain K) ρ s) r) i) /
      ((m - r + 1 : ℕ) : ℝ) ≤
      (s : ℝ) / ((m - r + 1 : ℕ) : ℝ) +
        Real.sqrt (((r + s : ℕ) : ℝ) * kl μ (markovPathDist (refChain K) m) /
          (2 * ((m - r + 1 : ℕ) : ℝ))) +
        (3 / 4 : ℝ) ^ (s / 2) := by
  have h := full_avg_condWindowTVToTarget_doeblin_le (refChain K) (refChain_doeblin K) hρ hμ hac
    hs hrm
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at h
  exact h

/-- **Theorem 4 Discrete Reference Chain Stationary Window TV Bound**:
    Specialization to `ρ = refStationary K`, giving the average conditional window TV to the
    stationary `r`-letter window `markovPathFromDist (refChain K) (refStationary K) r`. -/
theorem theorem4_refChain_stationary_condWindow_tv_le {K m r s : ℕ}
    {μ : (Fin m → Fin (K + 1)) → ℝ} (hμ : IsProb μ)
    (hac : AbsCont μ (markovPathDist (refChain K) m))
    (hs : 1 ≤ s) (hrm : r ≤ m) :
    (∑ i ∈ Finset.range (m - r + 1),
      condWindowTVToTarget r s μ
        (markovPathFromDist (refChain K) (refStationary K) r) i) /
      ((m - r + 1 : ℕ) : ℝ) ≤
      (s : ℝ) / ((m - r + 1 : ℕ) : ℝ) +
        Real.sqrt (((r + s : ℕ) : ℝ) * kl μ (markovPathDist (refChain K) m) /
          (2 * ((m - r + 1 : ℕ) : ℝ))) +
        (3 / 4 : ℝ) ^ (s / 2) := by
  have hstat := isStationary_refStationary K
  simpa [stepDist_of_stationary (refChain K) hstat s] using
    theorem4_refChain_full_avg_condWindow_tv_le hstat.prob hμ hac hs hrm

/-- **Theorem 4 Uniform Word Law + Discrete Reference Chain Stationary Window TV Bound**:
    Combines `RulerWindowTV.theorem4_uniform_window_tv_bound` with the two-step minorization
    mixing bound for `refChain K`. -/
theorem theorem4_refChain_uniform_stationary_condWindow_tv_le {K m r s : ℕ}
    {S : Finset (Fin m → Fin (K + 1))} (hS : S.Nonempty) {B : ℝ}
    (hQ_pos : ∀ x ∈ S, 0 < markovPathDist (refChain K) m x)
    (hQ_bound : ∀ x ∈ S, -Real.log (markovPathDist (refChain K) m x) ≤ B)
    (hs : 1 ≤ s) (hrm : r ≤ m) :
    let μ : (Fin m → Fin (K + 1)) → ℝ := fun x => if x ∈ S then (1 : ℝ) / S.card else 0
    (∑ i ∈ Finset.range (m - r + 1),
      condWindowTVToTarget r s μ
        (markovPathFromDist (refChain K) (refStationary K) r) i) /
      ((m - r + 1 : ℕ) : ℝ) ≤
      (s : ℝ) / ((m - r + 1 : ℕ) : ℝ) +
        Real.sqrt (((r + s : ℕ) : ℝ) * (B - Real.log (S.card : ℝ)) /
          (2 * ((m - r + 1 : ℕ) : ℝ))) +
        (3 / 4 : ℝ) ^ (s / 2) := by
  intro μ
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hμ : IsProb μ := by
    refine ⟨fun x => ?_, ?_⟩
    · dsimp [μ]; split_ifs; positivity; exact le_rfl
    · dsimp [μ]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      field_simp [hcard_pos.ne']
  have hac : AbsCont μ (markovPathDist (refChain K) m) := by
    intro x hx
    have hxS : x ∈ S := by
      by_contra hnot
      exact hx (by simp [μ, hnot])
    exact (hQ_pos x hxS).ne'
  have hkl := (theorem4_uniform_window_tv_bound (refChain K) hS hQ_pos hQ_bound hs hrm).1
  have hmain := theorem4_refChain_stationary_condWindow_tv_le hμ hac hs hrm
  have hN_pos : (0 : ℝ) < ((m - r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_mono :
      Real.sqrt (((r + s : ℕ) : ℝ) * kl μ (markovPathDist (refChain K) m) /
        (2 * ((m - r + 1 : ℕ) : ℝ))) ≤
      Real.sqrt (((r + s : ℕ) : ℝ) * (B - Real.log (S.card : ℝ)) /
        (2 * ((m - r + 1 : ℕ) : ℝ))) := by
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hkl (Nat.cast_nonneg _)) (by positivity)
  linarith

/-! ### Unconditional and joint random-start window TV `(I, X_I, ..., X_{I+r-1})` -/

/-- Projection of a length-`m` path onto the `r`-letter window starting at `i` (`i + r ≤ m`). -/
def windowSlice {m : ℕ} (i r : ℕ) (hi : i + r ≤ m) (x : Fin m → A) : Fin r → A :=
  fun t => x ⟨i + t.1, by omega⟩

/-- Marginal law of the `r`-letter window `[i, i + r)` under `μ`. -/
def windowMarginal {m : ℕ} (μ : (Fin m → A) → ℝ) (i r : ℕ) (hi : i + r ≤ m) : (Fin r → A) → ℝ :=
  pushforward (windowSlice i r hi) μ

/-- Joint law of `(I, X_I, ..., X_{I+r-1})` where `I` is uniform on `Fin (m - r + 1)`
    independent of `X ~ μ`. -/
noncomputable def jointRandWindow {m r : ℕ} (hrm : r ≤ m) (μ : (Fin m → A) → ℝ) :
    Fin (m - r + 1) × (Fin r → A) → ℝ :=
  fun p => ((1 : ℝ) / ((m - r + 1 : ℕ) : ℝ)) * windowMarginal μ p.1.1 r (by omega) p.2

/-- Product law `(I, W)` where `I` is uniform on `Fin (m - r + 1)` independent of `W ~ target`. -/
noncomputable def indepRandWindow (m r : ℕ) (target : (Fin r → A) → ℝ) :
    Fin (m - r + 1) × (Fin r → A) → ℝ :=
  fun p => ((1 : ℝ) / ((m - r + 1 : ℕ) : ℝ)) * target p.2

/-- Marginalization identity: for valid `s ≤ i`, `i + r ≤ m`, `1 ≤ s`, the window marginal
    `windowMarginal μ i r hi` is the mixture of conditional windows over prefixes of length `a = i - s + 1`. -/
lemma windowMarginal_eq_mix {m r s i : ℕ} {μ : (Fin m → A) → ℝ} (hμ : IsProb μ)
    (hs : 1 ≤ s) (hi1 : s ≤ i) (hi2 : i + r ≤ m) (w : Fin r → A) :
    let a := i - s + 1
    let gap := s - 1
    have hlen : a + (gap + r) ≤ m := by omega
    windowMarginal μ i r hi2 w =
      ∑ u : Fin a → A,
        prefixDist μ (le_trans (Nat.le_add_right a (gap + r)) hlen) u *
          pushforward (lastR gap r) (condBlock μ hlen u) w := by
  intro a gap hlen
  set ha' := le_trans (Nat.le_add_right a (gap + r)) hlen
  have hmul : ∀ u : Fin a → A,
      prefixDist μ ha' u * pushforward (lastR gap r) (condBlock μ hlen u) w =
      ∑ v ∈ Finset.univ.filter (fun v : Fin (gap + r) → A => lastR gap r v = w),
        prefixDist μ hlen (Fin.append u v) := by
    intro u
    unfold pushforward
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases h0 : prefixDist μ ha' u = 0
    · have hsum := sum_prefixDist_append μ hlen u
      rw [h0] at hsum
      have hv0 : prefixDist μ hlen (Fin.append u v) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun v' _ => pushforward_nonneg _ hμ.nonneg _)).mp hsum v (Finset.mem_univ v)
      rw [h0, zero_mul, hv0]
    · unfold condBlock
      exact mul_div_cancel₀ _ h0
  simp_rw [hmul]
  have hfilt :
      ∑ u : Fin a → A,
        ∑ v ∈ Finset.univ.filter (fun v : Fin (gap + r) → A => lastR gap r v = w),
          prefixDist μ hlen (Fin.append u v) =
      ∑ z ∈ Finset.univ.filter (fun z : Fin (a + (gap + r)) → A =>
          lastR gap r (splitEquiv a (gap + r) z).2 = w),
        prefixDist μ hlen z := by
    have hlhs :
        ∑ u : Fin a → A,
          ∑ v ∈ Finset.univ.filter (fun v : Fin (gap + r) → A => lastR gap r v = w),
            prefixDist μ hlen (Fin.append u v) =
        ∑ p : (Fin a → A) × (Fin (gap + r) → A),
          if lastR gap r p.2 = w then prefixDist μ hlen (Fin.append p.1 p.2) else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.sum_filter]
    have hrhs :
        ∑ z ∈ Finset.univ.filter (fun z : Fin (a + (gap + r)) → A =>
            lastR gap r (splitEquiv a (gap + r) z).2 = w),
          prefixDist μ hlen z =
        ∑ z : Fin (a + (gap + r)) → A,
          if lastR gap r (splitEquiv a (gap + r) z).2 = w then prefixDist μ hlen z else 0 := by
      rw [Finset.sum_filter]
    rw [hlhs, hrhs]
    refine (Fintype.sum_equiv (splitEquiv a (gap + r)) _ _ (fun z => ?_)).symm
    have hz : Fin.append (splitEquiv a (gap + r) z).1 (splitEquiv a (gap + r) z).2 = z :=
      (splitEquiv a (gap + r)).left_inv z
    rw [hz]
  rw [hfilt]
  unfold windowMarginal prefixDist pushforward
  calc
    ∑ x ∈ Finset.univ.filter (fun x : Fin m → A => windowSlice i r hi2 x = w), μ x
      = ∑ z ∈ Finset.univ.filter (fun z : Fin (a + (gap + r)) → A =>
            lastR gap r (splitEquiv a (gap + r) z).2 = w),
          ∑ x ∈ Finset.univ.filter (fun x : Fin m → A => prefixOf hlen x = z), μ x := by
          rw [← Finset.sum_biUnion]
          · congr 1
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
            constructor
            · intro hxw
              refine ⟨prefixOf hlen x, ?_, rfl⟩
              funext t
              have hidx : a + (gap + t.1) = i + t.1 := by omega
              change x ⟨a + (gap + t.1), _⟩ = w t
              rw [← hxw]
              unfold windowSlice
              congr 1; ext; exact hidx
            · rintro ⟨z, hzw, hxz⟩
              funext t
              have hidx : i + t.1 = a + (gap + t.1) := by omega
              change x ⟨i + t.1, _⟩ = w t
              rw [← hzw]
              have hval := congrFun hxz (Fin.natAdd a (Fin.natAdd gap t))
              change x ⟨i + t.1, _⟩ = z (Fin.natAdd a (Fin.natAdd gap t))
              rw [← hval]
              change x ⟨i + t.1, _⟩ = x ⟨a + (gap + t.1), _⟩
              congr 1; ext; exact hidx
          · intro z₁ _ z₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro x hx₁ hx₂
            exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)

/-- Convexity bound: marginal window TV at start `i` is bounded by `condWindowTVToTarget`. -/
lemma tv_windowMarginal_le_condWindowTVToTarget {m r s i : ℕ} {μ : (Fin m → A) → ℝ}
    (hμ : IsProb μ) {target : (Fin r → A) → ℝ} (htarget : IsProb target)
    (hi : i + r ≤ m) :
    tv (windowMarginal μ i r hi) target ≤ condWindowTVToTarget r s μ target i := by
  unfold condWindowTVToTarget
  split_ifs with h
  · set a := i - s + 1
    set gap := s - 1
    have hlen : a + (gap + r) ≤ m := by omega
    have ha' := le_trans (Nat.le_add_right a (gap + r)) hlen
    have hμa : IsProb (prefixDist μ ha') := hμ.pushforward (prefixOf ha')
    unfold tv
    calc
      (1 / 2 : ℝ) * ∑ w : Fin r → A, |windowMarginal μ i r hi w - target w|
        = (1 / 2 : ℝ) * ∑ w : Fin r → A,
            |∑ u : Fin a → A,
              prefixDist μ ha' u *
                (pushforward (lastR gap r) (condBlock μ hlen u) w - target w)| := by
            congr 1
            refine Finset.sum_congr rfl (fun w _ => ?_)
            rw [windowMarginal_eq_mix hμ h.2.2 h.1 hi w]
            congr 1
            simp_rw [mul_sub]
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hμa.sum_eq_one, one_mul]
      _ ≤ (1 / 2 : ℝ) * ∑ w : Fin r → A, ∑ u : Fin a → A,
            |prefixDist μ ha' u *
              (pushforward (lastR gap r) (condBlock μ hlen u) w - target w)| := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact Finset.sum_le_sum (fun w _ => Finset.abs_sum_le_sum_abs _ _)
      _ = (1 / 2 : ℝ) * ∑ w : Fin r → A, ∑ u : Fin a → A,
            prefixDist μ ha' u *
              |pushforward (lastR gap r) (condBlock μ hlen u) w - target w| := by
            congr 1
            refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun u _ => ?_))
            rw [abs_mul, abs_of_nonneg (hμa.nonneg u)]
      _ = (1 / 2 : ℝ) * ∑ u : Fin a → A, ∑ w : Fin r → A,
            prefixDist μ ha' u *
              |pushforward (lastR gap r) (condBlock μ hlen u) w - target w| := by
            rw [Finset.sum_comm]
      _ = ∑ u : Fin a → A,
            prefixDist μ ha' u *
              ((1 / 2 : ℝ) * ∑ w : Fin r → A,
                |pushforward (lastR gap r) (condBlock μ hlen u) w - target w|) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [← Finset.mul_sum]; ring
  · exact tv_le_one (hμ.pushforward _) htarget

/-- The joint TV distance between `(I, X_I, ..., X_{I+r-1})` and `(I, W)` with `I` uniform on
    `Fin (m - r + 1)` and independent of `W ~ target` is bounded by the average of
    `condWindowTVToTarget`. -/
theorem tv_jointRandWindow_le_avg_condWindowTVToTarget {m r s : ℕ} (hrm : r ≤ m)
    {μ : (Fin m → A) → ℝ} (hμ : IsProb μ) {target : (Fin r → A) → ℝ} (htarget : IsProb target) :
    tv (jointRandWindow hrm μ) (indepRandWindow m r target) ≤
      (∑ i ∈ Finset.range (m - r + 1), condWindowTVToTarget r s μ target i) /
        ((m - r + 1 : ℕ) : ℝ) := by
  have hN_pos : (0 : ℝ) < ((m - r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have htv_eq :
      tv (jointRandWindow hrm μ) (indepRandWindow m r target) =
      (∑ i : Fin (m - r + 1), tv (windowMarginal μ i.1 r (by omega)) target) /
        ((m - r + 1 : ℕ) : ℝ) := by
    unfold tv jointRandWindow indepRandWindow
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin (m - r + 1),
        ∑ w : Fin r → A,
          |(1 : ℝ) / ((m - r + 1 : ℕ) : ℝ) * windowMarginal μ i.1 r (by omega) w -
            (1 : ℝ) / ((m - r + 1 : ℕ) : ℝ) * target w| =
        ((1 : ℝ) / ((m - r + 1 : ℕ) : ℝ)) *
          ∑ w : Fin r → A, |windowMarginal μ i.1 r (by omega) w - target w| := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    simp_rw [hinner]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [htv_eq]
  apply div_le_div_of_nonneg_right _ hN_pos.le
  rw [← Fin.sum_univ_eq_sum_range (fun i => condWindowTVToTarget r s μ target i)]
  exact Finset.sum_le_sum (fun i _ => tv_windowMarginal_le_condWindowTVToTarget hμ htarget (by omega))

/-- **Theorem 4 Joint Random-Start Window TV Bound for `refChain K`**:
    Direct bound on `TV((I, X_I, ..., X_{I+r-1}), (I, W_1, ..., W_r))` where `W` is the stationary
    `r`-letter window of `refChain K` independent of uniform `I ∈ [0, m - r]`. -/
theorem theorem4_refChain_jointRandWindow_tv_le {K m r s : ℕ}
    {μ : (Fin m → Fin (K + 1)) → ℝ} (hμ : IsProb μ)
    (hac : AbsCont μ (markovPathDist (refChain K) m))
    (hs : 1 ≤ s) (hrm : r ≤ m) :
    tv (jointRandWindow hrm μ)
       (indepRandWindow m r (markovPathFromDist (refChain K) (refStationary K) r)) ≤
      (s : ℝ) / ((m - r + 1 : ℕ) : ℝ) +
        Real.sqrt (((r + s : ℕ) : ℝ) * kl μ (markovPathDist (refChain K) m) /
          (2 * ((m - r + 1 : ℕ) : ℝ))) +
        (3 / 4 : ℝ) ^ (s / 2) := by
  exact le_trans
    (tv_jointRandWindow_le_avg_condWindowTVToTarget (s := s) hrm hμ
      (isProb_markovPathFromDist (refChain K) (isProb_refStationary K) r))
    (theorem4_refChain_stationary_condWindow_tv_le hμ hac hs hrm)

end WindowTVComposition

end RulerMixing

#print axioms RulerMixing.tv_stepDist_doeblin
#print axioms RulerMixing.refChain_two_step_lower_bound
#print axioms RulerMixing.refChain_tv_mixing
#print axioms RulerMixing.refChain_tv_mixing_exp
#print axioms RulerMixing.refChain_window_tv_le
#print axioms RulerMixing.refChain_window_tv_stationary_le
#print axioms RulerMixing.theorem4_refChain_full_avg_condWindow_tv_le
#print axioms RulerMixing.theorem4_refChain_stationary_condWindow_tv_le
#print axioms RulerMixing.theorem4_refChain_uniform_stationary_condWindow_tv_le
#print axioms RulerMixing.theorem4_refChain_jointRandWindow_tv_le
