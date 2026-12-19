import Probability.Euler.TourFiber
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Explicit lower bounds on `TourFiber.cost` from the falling-factorial definition,
supporting Section 3 of `optimal.md` and the `hcost` hypothesis of `PathMoment`. -/
noncomputable section
open Classical Finset

namespace TourFiber

section Elementary

/-- Union-bound product inequality: `1 - ∑ g ≤ ∏ (1 - g)` for `0 ≤ g ≤ 1`. -/
theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ g i) (h1 : ∀ i ∈ s, g i ≤ 1) :
    1 - ∑ i ∈ s, g i ≤ ∏ i ∈ s, (1 - g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ g a := h0 a (Finset.mem_insert_self a t)
    have ha1 : g a ≤ 1 := h1 a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ g i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∀ i ∈ t, g i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ t, g i := Finset.sum_nonneg ht0
    have hih := ih ht0 ht1
    have hmul : (1 - g a) * (1 - ∑ i ∈ t, g i) ≤ (1 - g a) * ∏ i ∈ t, (1 - g i) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    have hquad : 1 - (g a + ∑ i ∈ t, g i) ≤ (1 - g a) * (1 - ∑ i ∈ t, g i) := by
      have hprod_nonneg : 0 ≤ g a * ∑ i ∈ t, g i := mul_nonneg ha0 hsum
      linarith [show (1 - g a) * (1 - ∑ i ∈ t, g i) =
        1 - (g a + ∑ i ∈ t, g i) + g a * ∑ i ∈ t, g i by ring]
    exact hquad.trans hmul

/-- Twice the sum of `0, 1, ..., k - 1` is at most `k^2`. -/
theorem two_mul_sum_range_le_sq (k : ℕ) :
    2 * ∑ i ∈ Finset.range k, (i : ℝ) ≤ (k : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hsq : ((k : ℝ) + 1) ^ 2 = (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1 := by ring
    linarith

/-- Sum of squares is at most square of sum for nonnegative reals. -/
theorem sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, g i ^ 2 ≤ (∑ i ∈ s, g i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ g a := h0 a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ g i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ t, g i := Finset.sum_nonneg ht0
    have hih := ih ht0
    have hcross : 0 ≤ 2 * g a * ∑ i ∈ t, g i := by positivity
    have hexp : (g a + ∑ i ∈ t, g i) ^ 2 =
        g a ^ 2 + 2 * g a * ∑ i ∈ t, g i + (∑ i ∈ t, g i) ^ 2 := by ring
    linarith

/-- Exact factorization of a falling factorial over `ℝ` when `k ≤ n`, proved directly from
`Nat.descFactorial`. -/
theorem descFactorial_cast_eq_pow_mul_prod (n k : ℕ) (hk : k ≤ n) :
    (n.descFactorial k : ℝ) =
      (n : ℝ) ^ k * ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    have hn_pos : 0 < n := lt_of_lt_of_le (Nat.succ_pos k) hk
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)
    rw [Nat.descFactorial_succ, Nat.cast_mul, ih hk_le, Finset.prod_range_succ, pow_succ]
    have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) * (1 - (k : ℝ) / (n : ℝ)) := by
      rw [Nat.cast_sub hk_le, mul_sub, mul_one, mul_div_cancel₀ _ hn_ne]
    rw [hsub]
    ring

end Elementary

section FiberCost

variable {X Z : Type} [Fintype X] [Fintype Z]

omit [Fintype Z] in
theorem pins_le_fiber (a : X → Z) (S : Set X) (z : Z) :
    pins a S z ≤ Nat.card {y // a y = z} := by
  unfold pins
  simp only [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_le _

/-- Partitioning `S` into its fibers under `a`. -/
def setFiberEquiv (a : X → Z) (S : Set X) :
    S ≃ Σ z : Z, {x : {i // a i = z} // x.val ∈ S} where
  toFun x := ⟨a x.val, ⟨x.val, rfl⟩, x.property⟩
  invFun p := ⟨p.2.val.val, p.2.property⟩
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨z, ⟨x, rfl⟩, hx⟩
    rfl

/-- Product of fiber sizes over pinned elements grouped by fiber. -/
theorem prod_fiber_eq_prod_pow_pins (a : X → Z) (S : Set X) :
    (∏ x : S, (Nat.card {y // a y = a x.val} : ℝ)) =
      ∏ z : Z, (Nat.card {y // a y = z} : ℝ) ^ (pins a S z) := by
  rw [Fintype.prod_equiv (setFiberEquiv a S)
    (fun x : S => (Nat.card {y // a y = a x.val} : ℝ))
    (fun p : Σ z : Z, {x : {i // a i = z} // x.val ∈ S} =>
      (Nat.card {y // a y = p.1} : ℝ))
    (fun _ => rfl)]
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro z _
  simp only [Finset.prod_const, Finset.card_univ, pins, Nat.card_eq_fintype_card]

/-- Total pins equals `Nat.card S`. -/
theorem sum_pins_eq_card (a : X → Z) (S : Set X) :
    ∑ z : Z, pins a S z = Nat.card S := by
  rw [Nat.card_congr (setFiberEquiv a S)]
  simp only [pins, Nat.card_eq_fintype_card, Fintype.card_sigma]

/-- Partitioning non-singleton pins in `S` by their fiber. -/
def nonsingletonFiberEquiv (a : X → Z) (S : Set X) :
    {x : S // Nat.card {y // a y = a x.val} ≠ 1} ≃
      Σ z : {z : Z // Nat.card {y // a y = z} ≠ 1},
        {x : {i // a i = z.val} // x.val ∈ S} where
  toFun x := ⟨⟨a x.val.val, x.property⟩, ⟨x.val.val, rfl⟩, x.val.property⟩
  invFun p := ⟨⟨p.2.val.val, p.2.property⟩, by
    simpa [p.2.val.property] using p.1.property⟩
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨z, hz⟩, ⟨⟨x, hax⟩, hx⟩⟩
    dsimp only at hax hx
    subst hax
    rfl

/-- Sum of `pins a S z` over non-singleton fibers equals the number of non-singleton pins. -/
theorem sum_pins_nonsingleton_eq_card (a : X → Z) (S : Set X) :
    ∑ z ∈ Finset.univ.filter (fun z : Z => Nat.card {y // a y = z} ≠ 1), pins a S z =
      Nat.card {x : S // Nat.card {y // a y = a x.val} ≠ 1} := by
  rw [Nat.card_congr (nonsingletonFiberEquiv a S)]
  have hsub :
      ∑ z ∈ Finset.univ.filter (fun z : Z => Nat.card {y // a y = z} ≠ 1), pins a S z =
        ∑ z : {z : Z // Nat.card {y // a y = z} ≠ 1}, pins a S z.val :=
    Finset.sum_subtype (Finset.univ.filter (fun z : Z => Nat.card {y // a y = z} ≠ 1))
      (fun _ => by simp) (fun z => pins a S z)
  rw [hsub]
  simp only [pins, Nat.card_eq_fintype_card, Fintype.card_sigma]

/-- Exact factorization of `(cost a S : ℝ)` into the full fiber product times the falling-factorial ratio. -/
theorem cost_cast_eq_prod_mul_ratio (a : X → Z) (S : Set X) :
    (cost a S : ℝ) =
      (∏ x : S, (Nat.card {y // a y = a x.val} : ℝ)) *
        ∏ z : Z, ∏ i ∈ Finset.range (pins a S z),
          (1 - (i : ℝ) / (Nat.card {y // a y = z} : ℝ)) := by
  unfold cost
  rw [Nat.cast_prod, prod_fiber_eq_prod_pow_pins, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro z _
  exact descFactorial_cast_eq_pow_mul_prod _ _ (pins_le_fiber a S z)

/-- Strengthened lower bound on `TourFiber.cost` using the number of non-singleton pins
and the sharper `1 / (2 * D)` factor. -/
theorem cost_lower_bound_nonsingleton_half (a : X → Z) (S : Set X) (D : ℝ) (hD : 0 < D)
    (hfiber : ∀ x : S, Nat.card {y // a y = a x.val} = 1 ∨
      D ≤ (Nat.card {y // a y = a x.val} : ℝ)) :
    (∏ x : S, (Nat.card {y // a y = a x.val} : ℝ)) *
      (1 - (Nat.card {x : S // Nat.card {y // a y = a x.val} ≠ 1} : ℝ) ^ 2 / (2 * D)) ≤
    (cost a S : ℝ) := by
  rw [cost_cast_eq_prod_mul_ratio]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun x _ => Nat.cast_nonneg _)
  let s : Finset (Σ _ : Z, ℕ) :=
    Finset.univ.sigma (fun z : Z => Finset.range (pins a S z))
  let g : (Σ _ : Z, ℕ) → ℝ :=
    fun p => (p.2 : ℝ) / (Nat.card {y // a y = p.1} : ℝ)
  have hg0 : ∀ p ∈ s, 0 ≤ g p := fun p _ => by
    dsimp [g]
    positivity
  have hg1 : ∀ p ∈ s, g p ≤ 1 := by
    intro p hp
    rcases p with ⟨z, i⟩
    have hi : i < pins a S z := Finset.mem_range.mp (Finset.mem_sigma.mp hp).2
    have hle : i ≤ Nat.card {y // a y = z} :=
      le_trans (le_of_lt hi) (pins_le_fiber a S z)
    have hfpos : (0 : ℝ) < (Nat.card {y // a y = z} : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.zero_lt_of_lt hi) (pins_le_fiber a S z))
    dsimp [g]
    exact (div_le_one hfpos).mpr (Nat.cast_le.mpr hle)
  have hprod : 1 - ∑ z : Z, ∑ i ∈ Finset.range (pins a S z),
      (i : ℝ) / (Nat.card {y // a y = z} : ℝ) ≤
      ∏ z : Z, ∏ i ∈ Finset.range (pins a S z),
        (1 - (i : ℝ) / (Nat.card {y // a y = z} : ℝ)) := by
    simpa [s, g, Finset.sum_sigma, Finset.prod_sigma] using one_sub_sum_le_prod s g hg0 hg1
  let A : Finset Z := Finset.univ.filter (fun z : Z => Nat.card {y // a y = z} ≠ 1)
  have hsum_le :
      ∑ z : Z, ∑ i ∈ Finset.range (pins a S z),
          (i : ℝ) / (Nat.card {y // a y = z} : ℝ) ≤
        (Nat.card {x : S // Nat.card {y // a y = a x.val} ≠ 1} : ℝ) ^ 2 / (2 * D) := by
    have hsplit :
        ∑ z : Z, ∑ i ∈ Finset.range (pins a S z),
            (i : ℝ) / (Nat.card {y // a y = z} : ℝ) =
          ∑ z ∈ A, ∑ i ∈ Finset.range (pins a S z),
            (i : ℝ) / (Nat.card {y // a y = z} : ℝ) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ A)
      intro z _ hzA
      have hf1 : Nat.card {y // a y = z} = 1 := by
        simpa [A] using hzA
      have hp1 : pins a S z ≤ 1 := hf1 ▸ pins_le_fiber a S z
      apply Finset.sum_eq_zero
      intro i hi
      have hi0 : i = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_le (Finset.mem_range.mp hi) hp1)
      simp [hi0]
    rw [hsplit]
    have hterm : ∀ z ∈ A,
        ∑ i ∈ Finset.range (pins a S z), (i : ℝ) / (Nat.card {y // a y = z} : ℝ) ≤
          (pins a S z : ℝ) ^ 2 / (2 * D) := by
      intro z hzA
      have hne1 : Nat.card {y // a y = z} ≠ 1 := (Finset.mem_filter.mp hzA).2
      rcases Nat.eq_zero_or_pos (pins a S z) with hp0 | hppos
      · simp [hp0]
      have hne : Nonempty {x : {i // a i = z} // x.val ∈ S} :=
        Nat.card_pos_iff.mp hppos |>.1
      rcases hne with ⟨⟨⟨x, hax⟩, hxS⟩⟩
      have hDz : D ≤ (Nat.card {y // a y = z} : ℝ) := by
        rcases hfiber ⟨x, hxS⟩ with h1 | hge
        · exfalso
          exact hne1 (hax ▸ h1)
        · exact hax ▸ hge
      have hinner :
          ∑ i ∈ Finset.range (pins a S z), (i : ℝ) / (Nat.card {y // a y = z} : ℝ) ≤
            (∑ i ∈ Finset.range (pins a S z), (i : ℝ)) / D := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i _
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg i) hD hDz
      have hhalf :
          (∑ i ∈ Finset.range (pins a S z), (i : ℝ)) / D ≤
            (pins a S z : ℝ) ^ 2 / (2 * D) := by
        have h2 : 2 * ∑ i ∈ Finset.range (pins a S z), (i : ℝ) ≤ (pins a S z : ℝ) ^ 2 :=
          two_mul_sum_range_le_sq (pins a S z)
        rw [div_le_div_iff₀ hD (by positivity)]
        nlinarith
      exact hinner.trans hhalf
    calc
      ∑ z ∈ A, ∑ i ∈ Finset.range (pins a S z),
          (i : ℝ) / (Nat.card {y // a y = z} : ℝ)
        ≤ ∑ z ∈ A, (pins a S z : ℝ) ^ 2 / (2 * D) := Finset.sum_le_sum hterm
      _ = (∑ z ∈ A, (pins a S z : ℝ) ^ 2) / (2 * D) := by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul]
      _ ≤ (∑ z ∈ A, (pins a S z : ℝ)) ^ 2 / (2 * D) := by
          exact div_le_div_of_nonneg_right
            (sum_sq_le_sq_sum A (fun z => (pins a S z : ℝ)) fun _ _ => Nat.cast_nonneg _)
            (by positivity)
      _ = (Nat.card {x : S // Nat.card {y // a y = a x.val} ≠ 1} : ℝ) ^ 2 / (2 * D) := by
          rw [← Nat.cast_sum, sum_pins_nonsingleton_eq_card]
  linarith

/-- Strengthened lower bound on `TourFiber.cost` using the number of non-singleton pins. -/
theorem cost_lower_bound_nonsingleton (a : X → Z) (S : Set X) (D : ℝ) (hD : 0 < D)
    (hfiber : ∀ x : S, Nat.card {y // a y = a x.val} = 1 ∨
      D ≤ (Nat.card {y // a y = a x.val} : ℝ)) :
    (∏ x : S, (Nat.card {y // a y = a x.val} : ℝ)) *
      (1 - (Nat.card {x : S // Nat.card {y // a y = a x.val} ≠ 1} : ℝ) ^ 2 / D) ≤
    (cost a S : ℝ) := by
  have h := cost_lower_bound_nonsingleton_half a S D hD hfiber
  have hQ : 0 ≤ (Nat.card {x : S // Nat.card {y // a y = a x.val} ≠ 1} : ℝ) ^ 2 := sq_nonneg _
  have hdiv :
      (Nat.card {x : S // Nat.card {y // a y = a x.val} ≠ 1} : ℝ) ^ 2 / (2 * D) ≤
        (Nat.card {x : S // Nat.card {y // a y = a x.val} ≠ 1} : ℝ) ^ 2 / D :=
    div_le_div_of_nonneg_left hQ hD (by linarith)
  have hle :
      1 - (Nat.card {x : S // Nat.card {y // a y = a x.val} ≠ 1} : ℝ) ^ 2 / D ≤
        1 - (Nat.card {x : S // Nat.card {y // a y = a x.val} ≠ 1} : ℝ) ^ 2 / (2 * D) := by
    linarith
  exact (mul_le_mul_of_nonneg_left hle (Finset.prod_nonneg fun x _ => Nat.cast_nonneg _)).trans h

/-- Lower bound on `TourFiber.cost`: if every pinned fiber has size `1` or at least `D > 0`,
and `P = Nat.card S`, then `(∏ x : S, fiber(a x)) * (1 - P^2 / D) ≤ cost a S`. -/
theorem cost_lower_bound (a : X → Z) (S : Set X) (D : ℝ) (hD : 0 < D)
    (hfiber : ∀ x : S, Nat.card {y // a y = a x.val} = 1 ∨
      D ≤ (Nat.card {y // a y = a x.val} : ℝ)) :
    (∏ x : S, (Nat.card {y // a y = a x.val} : ℝ)) *
      (1 - (Nat.card S : ℝ) ^ 2 / D) ≤
    (cost a S : ℝ) := by
  have h := cost_lower_bound_nonsingleton a S D hD hfiber
  have hcard :
      Nat.card {x : S // Nat.card {y // a y = a x.val} ≠ 1} ≤ Nat.card S := by
    simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_le _
  have hsq :
      (Nat.card {x : S // Nat.card {y // a y = a x.val} ≠ 1} : ℝ) ^ 2 ≤
        (Nat.card S : ℝ) ^ 2 := by
    have hc : (Nat.card {x : S // Nat.card {y // a y = a x.val} ≠ 1} : ℝ) ≤ (Nat.card S : ℝ) :=
      Nat.cast_le.mpr hcard
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.card {x : S // Nat.card {y // a y = a x.val} ≠ 1})]
  have hdiv :
      (Nat.card {x : S // Nat.card {y // a y = a x.val} ≠ 1} : ℝ) ^ 2 / D ≤
        (Nat.card S : ℝ) ^ 2 / D :=
    div_le_div_of_nonneg_right hsq hD.le
  have hle :
      1 - (Nat.card S : ℝ) ^ 2 / D ≤
        1 - (Nat.card {x : S // Nat.card {y // a y = a x.val} ≠ 1} : ℝ) ^ 2 / D := by
    linarith
  exact (mul_le_mul_of_nonneg_left hle (Finset.prod_nonneg fun x _ => Nat.cast_nonneg _)).trans h

/-- Reciprocal form ready for `PathMoment`'s `hcost` hypothesis on a single `cost a S`. -/
theorem one_le_inv_mul_cost (a : X → Z) (S : Set X) (D : ℝ) (hD : 0 < D)
    (hfiber : ∀ x : S, Nat.card {y // a y = a x.val} = 1 ∨
      D ≤ (Nat.card {y // a y = a x.val} : ℝ))
    (hpos : 0 < 1 - (Nat.card S : ℝ) ^ 2 / D) :
    1 ≤ ((1 - (Nat.card S : ℝ) ^ 2 / D)⁻¹ *
      ∏ x : S, (Nat.card {y // a y = a x.val} : ℝ)⁻¹) * (cost a S : ℝ) := by
  have hprod_pos : 0 < ∏ x : S, (Nat.card {y // a y = a x.val} : ℝ) := by
    apply Finset.prod_pos
    intro x _
    rcases hfiber x with h1 | hge
    · rw [h1]; norm_num
    · exact lt_of_lt_of_le hD hge
  have hB_nonneg : 0 ≤ (1 - (Nat.card S : ℝ) ^ 2 / D)⁻¹ *
      ∏ x : S, (Nat.card {y // a y = a x.val} : ℝ)⁻¹ := by
    apply mul_nonneg (inv_nonneg.mpr hpos.le)
    exact Finset.prod_nonneg fun x _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have hlow := cost_lower_bound a S D hD hfiber
  have hmul := mul_le_mul_of_nonneg_left hlow hB_nonneg
  have hcancel :
      ((1 - (Nat.card S : ℝ) ^ 2 / D)⁻¹ *
        ∏ x : S, (Nat.card {y // a y = a x.val} : ℝ)⁻¹) *
        ((∏ x : S, (Nat.card {y // a y = a x.val} : ℝ)) *
          (1 - (Nat.card S : ℝ) ^ 2 / D)) = 1 := by
    rw [Finset.prod_inv_distrib]
    have hpne : (∏ x : S, (Nat.card {y // a y = a x.val} : ℝ)) ≠ 0 := hprod_pos.ne'
    have h1ne : (1 - (Nat.card S : ℝ) ^ 2 / D) ≠ 0 := hpos.ne'
    calc
      ((1 - (Nat.card S : ℝ) ^ 2 / D)⁻¹ * (∏ x : S, (Nat.card {y // a y = a x.val} : ℝ))⁻¹) *
          ((∏ x : S, (Nat.card {y // a y = a x.val} : ℝ)) * (1 - (Nat.card S : ℝ) ^ 2 / D))
        = ((1 - (Nat.card S : ℝ) ^ 2 / D)⁻¹ * (1 - (Nat.card S : ℝ) ^ 2 / D)) *
          ((∏ x : S, (Nat.card {y // a y = a x.val} : ℝ))⁻¹ *
            (∏ x : S, (Nat.card {y // a y = a x.val} : ℝ))) := by ring
      _ = 1 * 1 := by rw [inv_mul_cancel₀ h1ne, inv_mul_cancel₀ hpne]
      _ = 1 := one_mul 1
  linarith

/-- Two-factor reciprocal form directly matching `Trace.charge = cost row S₁ * cost dst S₂`
for `PathMoment`'s `hcost`. -/
theorem one_le_inv_mul_cost_mul_cost {X₁ Z₁ X₂ Z₂ : Type}
    [Fintype X₁] [Fintype Z₁] [Fintype X₂] [Fintype Z₂]
    (a₁ : X₁ → Z₁) (S₁ : Set X₁) (D₁ : ℝ) (hD₁ : 0 < D₁)
    (hf₁ : ∀ x : S₁, Nat.card {y // a₁ y = a₁ x.val} = 1 ∨
      D₁ ≤ (Nat.card {y // a₁ y = a₁ x.val} : ℝ))
    (hpos₁ : 0 < 1 - (Nat.card S₁ : ℝ) ^ 2 / D₁)
    (a₂ : X₂ → Z₂) (S₂ : Set X₂) (D₂ : ℝ) (hD₂ : 0 < D₂)
    (hf₂ : ∀ x : S₂, Nat.card {y // a₂ y = a₂ x.val} = 1 ∨
      D₂ ≤ (Nat.card {y // a₂ y = a₂ x.val} : ℝ))
    (hpos₂ : 0 < 1 - (Nat.card S₂ : ℝ) ^ 2 / D₂) :
    1 ≤ (((1 - (Nat.card S₁ : ℝ) ^ 2 / D₁)⁻¹ *
        ∏ x : S₁, (Nat.card {y // a₁ y = a₁ x.val} : ℝ)⁻¹) *
      ((1 - (Nat.card S₂ : ℝ) ^ 2 / D₂)⁻¹ *
        ∏ x : S₂, (Nat.card {y // a₂ y = a₂ x.val} : ℝ)⁻¹)) *
      ((cost a₁ S₁ * cost a₂ S₂ : ℕ) : ℝ) := by
  have h1 := one_le_inv_mul_cost a₁ S₁ D₁ hD₁ hf₁ hpos₁
  have h2 := one_le_inv_mul_cost a₂ S₂ D₂ hD₂ hf₂ hpos₂
  have hmul : 1 * 1 ≤
      (((1 - (Nat.card S₁ : ℝ) ^ 2 / D₁)⁻¹ *
        ∏ x : S₁, (Nat.card {y // a₁ y = a₁ x.val} : ℝ)⁻¹) * (cost a₁ S₁ : ℝ)) *
      (((1 - (Nat.card S₂ : ℝ) ^ 2 / D₂)⁻¹ *
        ∏ x : S₂, (Nat.card {y // a₂ y = a₂ x.val} : ℝ)⁻¹) * (cost a₂ S₂ : ℝ)) :=
    mul_le_mul h1 h2 zero_le_one (le_trans zero_le_one h1)
  rw [Nat.cast_mul]
  linarith [show (((1 - (Nat.card S₁ : ℝ) ^ 2 / D₁)⁻¹ *
      ∏ x : S₁, (Nat.card {y // a₁ y = a₁ x.val} : ℝ)⁻¹) *
    ((1 - (Nat.card S₂ : ℝ) ^ 2 / D₂)⁻¹ *
      ∏ x : S₂, (Nat.card {y // a₂ y = a₂ x.val} : ℝ)⁻¹)) *
    ((cost a₁ S₁ : ℝ) * (cost a₂ S₂ : ℝ)) =
    (((1 - (Nat.card S₁ : ℝ) ^ 2 / D₁)⁻¹ *
      ∏ x : S₁, (Nat.card {y // a₁ y = a₁ x.val} : ℝ)⁻¹) * (cost a₁ S₁ : ℝ)) *
    (((1 - (Nat.card S₂ : ℝ) ^ 2 / D₂)⁻¹ *
      ∏ x : S₂, (Nat.card {y // a₂ y = a₂ x.val} : ℝ)⁻¹) * (cost a₂ S₂ : ℝ)) by ring]

#print axioms cost_lower_bound_nonsingleton_half
#print axioms cost_lower_bound_nonsingleton
#print axioms cost_lower_bound
#print axioms one_le_inv_mul_cost
#print axioms one_le_inv_mul_cost_mul_cost

end FiberCost
end TourFiber
