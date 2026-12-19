import Counting.Inventory.BinomialMode
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
namespace Inventory
noncomputable section

/-- Multiplicative cancellation for a reflected diagonal in a threshold matrix. -/
theorem reflect_product (n : ℕ) (G : ℕ → ℕ) (H : ℕ → ℝ)
    (hf : ∀ i ∈ Icc 1 n, (G i : ℝ) = H i * H (n+1-i)) :
    (∏ i ∈ Icc 1 n, (G i : ℝ) ^ G i) =
    (∏ i ∈ Icc 1 n, (H i ^ 2) ^ G i) := by
  have hr (i : ℕ) (hi : i ∈ Icc 1 n) : n+1-i ∈ Icc 1 n := by
    simp only [mem_Icc] at *
    omega
  have inv (i : ℕ) (hi : i ∈ Icc 1 n) : n+1-(n+1-i) = i := by
    rw [mem_Icc] at hi
    omega
  have sym (i : ℕ) (hi : i ∈ Icc 1 n) : G (n+1-i) = G i := by
    apply Nat.cast_injective (R := ℝ)
    rw [hf _ (hr i hi), inv i hi, hf i hi, mul_comm]
  have eq : (∏ i ∈ Icc 1 n, H (n+1-i) ^ G i) =
      ∏ i ∈ Icc 1 n, H i ^ G i := by
    apply prod_bij (fun i _ => n+1-i) hr
    · intro i hi j hj hij
      rw [← inv i hi, ← inv j hj, hij]
    · intro j hj
      exact ⟨_,hr j hj,inv j hj⟩
    · intro i hi
      rw [sym i hi]
  calc
    _ = ∏ i ∈ Icc 1 n, H i ^ G i * H (n+1-i) ^ G i := by
      apply prod_congr rfl
      intro i hi
      rw [hf i hi, mul_pow]
    _ = _ := by
      rw [prod_mul_distrib, eq, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ => by rw [sq, mul_pow]


theorem cancellation (n : ℕ) (G b : ℕ → ℕ) (H : ℕ → ℝ)
    (hb : ∀ i ∈ Icc 1 n, b i ≤ G i)
    (hf : ∀ i ∈ Icc 1 n, (G i : ℝ) = H i * H (n+1-i))
    (hH : H 0 = 0)
    (hd : ∀ i ∈ Icc 1 n, (b i : ℝ) = H i * (H (n+1-i) - H (n-i))) :
    (∏ i ∈ Icc 1 n, (G i : ℝ)^G i) =
      (∏ i ∈ Icc 1 n, (H i ^ 2)^b i) *
      (∏ i ∈ Icc 1 n, ((G i-b i : ℕ) : ℝ)^(G i-b i)) := by
  have hres (i : ℕ) (hi : i ∈ Icc 1 n) :
      ((G i - b i : ℕ) : ℝ) = H i * H (n-i) := by
    rw [Nat.cast_sub (hb i hi), hf i hi, hd i hi]
    ring
  have lower :
      (∏ i ∈ Icc 1 n, ((G i-b i : ℕ) : ℝ)^(G i-b i)) =
      ∏ i ∈ Icc 1 n, (H i ^ 2)^(G i-b i) := by
    cases n with
    | zero => simp
    | succ k =>
      have ht : G (k+1) - b (k+1) = 0 := by
        have he := hres (k+1) (by simp)
        simpa [hH] using he
      rw [prod_Icc_succ_top (by omega),prod_Icc_succ_top (by omega)]
      simp only [ht, pow_zero, mul_one]
      exact reflect_product k (fun i => G i-b i) H (fun i hi => hres i (by
        simp only [mem_Icc] at *
        omega))
  rw [reflect_product n G H hf, lower, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  rw [← pow_add, Nat.add_sub_of_le (hb i hi)]

#print axioms cancellation

/-- The normalization cost is polynomial per letter type. Unlike a
permanent lower bound, this statement keeps all endpoint constants. -/
theorem inventory_bound (n : ℕ) (G b : ℕ → ℕ) (H : ℕ → ℝ)
    (hb : ∀ i ∈ Icc 1 n, b i ≤ G i)
    (hf : ∀ i ∈ Icc 1 n, (G i : ℝ) = H i * H (n+1-i))
    (hH : H 0 = 0) (hp : ∀ i ∈ Icc 1 n, 0 < H i)
    (hd : ∀ i ∈ Icc 1 n, (b i : ℝ) = H i * (H (n+1-i) - H (n-i))) :
    1 ≤ (∏ i ∈ Icc 1 n, ((G i : ℝ)+1)) *
        (∏ i ∈ Icc 1 n, ((G i).choose (b i) : ℝ)) *
        (∏ i ∈ Icc 1 n, ((b i : ℝ) / H i ^ 2) ^ b i) := by
  have h : (∏ i ∈ Icc 1 n, (G i : ℝ)^G i) ≤
      ∏ i ∈ Icc 1 n, ((G i : ℝ)+1) * ((G i).choose (b i) : ℝ) *
        (b i : ℝ)^b i * ((G i - b i : ℕ) : ℝ)^(G i-b i) :=
    prod_le_prod (fun _ _ => by positivity) (fun i hi => binomial_mode _ _ (hb i hi))
  have hpos : 0 < ∏ i ∈ Icc 1 n, ((G i - b i : ℕ) : ℝ)^(G i-b i) := by
    apply prod_pos
    intro i _
    by_cases e : G i - b i = 0
    · simp [e]
    · exact pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero e)) _
  rw [cancellation n G b H hb hf hH hd,
    prod_mul_distrib, prod_mul_distrib, prod_mul_distrib] at h
  have hden : 0 < ∏ i ∈ Icc 1 n, (H i ^ 2)^b i :=
    prod_pos (fun i hi => pow_pos (pow_pos (hp i hi) _) _)
  simp only [div_pow, prod_div_distrib]
  rw [← mul_div_assoc, le_div_iff₀ hden, one_mul]
  exact le_of_mul_le_mul_right h hpos

#print axioms inventory_bound
end
end Inventory
