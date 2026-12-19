import Foundations.Adjacency
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
  Lower bound on the number of valid unlabelled gap words for an arbitrary
  inventory `b : ℕ → ℕ` on `1..N` with adjacency threshold `T = N + 1`:

    `∏ i ∈ Icc 1 N, (G i).choose (b i) ≤ (Adjacency.validWords (N + 1) (Adjacency.inventoryList b N)).length`

  where `G i = (∑ j ∈ Icc 1 N, b j) - (∑ j ∈ Icc 1 (i - 1), b j) - (∑ j ∈ Icc 1 (N - i), b j)`.

  Bridges `Adjacency.lean` and `Inventory.lean` without depending on `Inventory.lean`.
-/

open Finset

namespace InventoryCount

/-- Prefix sum `∑_{j=1}^k b j`. -/
def prefixSum (b : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Icc 1 k, b j

/-- Effective available count `G_i` at layer `i` for inventory `b` on `1..N`:
    `G_i = ∑_{j=1}^N b j - ∑_{j=1}^{i-1} b j - ∑_{j=1}^{N-i} b j`. -/
def gapCount (b : ℕ → ℕ) (N i : ℕ) : ℕ :=
  (∑ j ∈ Icc 1 N, b j) - (∑ j ∈ Icc 1 (i - 1), b j) - (∑ j ∈ Icc 1 (N - i), b j)

/-! ## 1. Basic identities for `Adjacency.fact`, `invFact`, and `inventoryList` -/

theorem fact_eq_factorial : ∀ n : ℕ, Adjacency.fact n = n.factorial
  | 0 => rfl
  | n + 1 => by
    simp only [Adjacency.fact, Nat.factorial_succ, fact_eq_factorial n]

theorem invFact_eq_prod_factorial (b : ℕ → ℕ) :
    ∀ N : ℕ, Adjacency.invFact b N = ∏ i ∈ Icc 1 N, (b i).factorial
  | 0 => by simp [Adjacency.invFact]
  | N + 1 => by
    rw [Adjacency.invFact, invFact_eq_prod_factorial b N, fact_eq_factorial,
      Finset.prod_Icc_succ_top (by omega)]

theorem invFact_pos (b : ℕ → ℕ) (N : ℕ) : 0 < Adjacency.invFact b N := by
  rw [invFact_eq_prod_factorial]
  exact Finset.prod_pos fun _ _ => Nat.factorial_pos _

theorem length_inventoryList (b : ℕ → ℕ) :
    ∀ k : ℕ, (Adjacency.inventoryList b k).length = prefixSum b k
  | 0 => by simp [Adjacency.inventoryList, prefixSum]
  | k + 1 => by
    simp only [Adjacency.inventoryList, List.length_append, List.length_replicate,
      length_inventoryList b k, prefixSum]
    rw [Finset.sum_Icc_succ_top (by omega)]

theorem countP_inventoryList (b : ℕ → ℕ) (p : ℕ → Bool) :
    ∀ k : ℕ, (Adjacency.inventoryList b k).countP p = ∑ j ∈ Icc 1 k, if p j then b j else 0
  | 0 => by simp [Adjacency.inventoryList]
  | k + 1 => by
    simp only [Adjacency.inventoryList, List.countP_append, countP_inventoryList b p k,
      List.countP_replicate]
    rw [Finset.sum_Icc_succ_top (by omega)]

/-! ## 2. Layer-by-layer factorization of `Adjacency.adjProduct` into falling factorials -/

private theorem zipIdx_append_eq {α : Type*} (l₁ l₂ : List α) :
    ∀ s : ℕ, (l₁ ++ l₂).zipIdx s = l₁.zipIdx s ++ l₂.zipIdx (s + l₁.length) := by
  induction l₁ with
  | nil => intro s; simp
  | cons a as ih =>
    intro s
    simp only [List.cons_append, List.zipIdx_cons, List.length_cons]
    have hidx : s + 1 + as.length = s + (as.length + 1) := by omega
    rw [ih (s + 1), hidx]

private theorem listProd_map_zipIdx_replicate (f : ℕ → ℕ → ℕ) (v : ℕ) :
    ∀ (m s : ℕ),
      Adjacency.listProd (((List.replicate m v).zipIdx s).map (fun x => f x.2 x.1)) =
        ∏ t ∈ range m, f (s + t) v
  | 0, s => by simp [Adjacency.listProd]
  | m + 1, s => by
    simp only [List.replicate_succ, List.zipIdx_cons, List.map_cons, Adjacency.listProd]
    rw [listProd_map_zipIdx_replicate f v m (s + 1), Finset.prod_range_succ', Nat.mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    congr 1; omega

private theorem listProd_map_zipIdx_inventoryList (b : ℕ → ℕ) (f : ℕ → ℕ → ℕ) :
    ∀ k : ℕ,
      Adjacency.listProd (((Adjacency.inventoryList b k).zipIdx).map (fun x => f x.2 x.1)) =
        ∏ i ∈ Icc 1 k, ∏ t ∈ range (b i), f (prefixSum b (i - 1) + t) i
  | 0 => by simp [Adjacency.inventoryList, Adjacency.listProd]
  | k + 1 => by
    simp only [Adjacency.inventoryList]
    rw [zipIdx_append_eq, Nat.zero_add, List.map_append, Adjacency.listProd_append,
      listProd_map_zipIdx_inventoryList b f k, length_inventoryList b k,
      listProd_map_zipIdx_replicate, Finset.prod_Icc_succ_top (by omega)]
    simp

theorem prod_range_sub_eq_descFactorial (a : ℕ) :
    ∀ m : ℕ, (∏ t ∈ range m, (a - t)) = a.descFactorial m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.prod_range_succ, prod_range_sub_eq_descFactorial a m,
      Nat.descFactorial_succ, Nat.mul_comm]

theorem adjFactor_add_index (T : ℕ) (ws : List ℕ) (j t w : ℕ) :
    Adjacency.adjFactor T ws (j + t) w = Adjacency.adjFactor T ws j w - t := by
  unfold Adjacency.adjFactor
  split_ifs <;> omega

/-- Layer-by-layer falling-factorial factorization of `Adjacency.adjProduct` for any
    threshold `T` and inventory `b` on `1..N`, where every step's compatibility count
    depends on the full inventory `Adjacency.inventoryList b N`. -/
theorem adjProduct_inventoryList_eq_prod_descFactorial (T : ℕ) (b : ℕ → ℕ) (N : ℕ) :
    Adjacency.adjProduct T (Adjacency.inventoryList b N) =
      ∏ i ∈ Icc 1 N,
        (Adjacency.adjFactor T (Adjacency.inventoryList b N) (prefixSum b (i - 1)) i).descFactorial
          (b i) := by
  unfold Adjacency.adjProduct
  rw [listProd_map_zipIdx_inventoryList b
    (fun j w => Adjacency.adjFactor T (Adjacency.inventoryList b N) j w) N]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← prod_range_sub_eq_descFactorial]
  refine Finset.prod_congr rfl fun t _ => ?_
  exact adjFactor_add_index T (Adjacency.inventoryList b N) (prefixSum b (i - 1)) t i

/-! ## 3. Compatibility count and layerwise bound at threshold `T = N + 1` -/

theorem compatCount_inventoryList (b : ℕ → ℕ) (N i : ℕ) (hi : i ∈ Icc 1 N) :
    Adjacency.compatCount (N + 1) (Adjacency.inventoryList b N) i =
      prefixSum b N - prefixSum b (N - i) := by
  rw [mem_Icc] at hi
  unfold Adjacency.compatCount
  rw [countP_inventoryList]
  have hsub : Icc 1 (N - i) ⊆ Icc 1 N := Icc_subset_Icc_right (by omega)
  have hcompl :
      (∑ j ∈ Icc 1 N, if decide (j + i ≥ N + 1) then b j else 0) + prefixSum b (N - i) =
        prefixSum b N := by
    unfold prefixSum
    have hsplit :
        (∑ j ∈ Icc 1 (N - i), b j) =
          ∑ j ∈ Icc 1 N, if decide (j + i ≥ N + 1) then 0 else b j := by
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [mem_Icc] at hj
        have hlt : ¬ (j + i ≥ N + 1) := by omega
        simp [hlt]
      · intro j hj hnot
        rw [mem_Icc] at hj hnot
        have hge : j + i ≥ N + 1 := by omega
        simp [hge]
    rw [hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j + i ≥ N + 1 <;> simp [h]
  omega

theorem gapCount_le_adjFactor (b : ℕ → ℕ) (N i : ℕ) (hi : i ∈ Icc 1 N) :
    gapCount b N i ≤
      Adjacency.adjFactor (N + 1) (Adjacency.inventoryList b N) (prefixSum b (i - 1)) i := by
  unfold gapCount Adjacency.adjFactor
  rw [compatCount_inventoryList b N i hi]
  unfold prefixSum
  split_ifs <;> omega

theorem descFactorial_mono_left {a a' : ℕ} (h : a ≤ a') (k : ℕ) :
    a.descFactorial k ≤ a'.descFactorial k := by
  rw [← prod_range_sub_eq_descFactorial, ← prod_range_sub_eq_descFactorial]
  exact Finset.prod_le_prod' fun t _ => Nat.sub_le_sub_right h t

/-- Falling-factorial lower bound for `Adjacency.adjProduct` at threshold `T = N + 1`. -/
theorem prod_descFactorial_le_adjProduct (b : ℕ → ℕ) (N : ℕ) :
    (∏ i ∈ Icc 1 N, (gapCount b N i).descFactorial (b i)) ≤
      Adjacency.adjProduct (N + 1) (Adjacency.inventoryList b N) := by
  rw [adjProduct_inventoryList_eq_prod_descFactorial]
  exact Finset.prod_le_prod' fun i hi =>
    descFactorial_mono_left (gapCount_le_adjFactor b N i hi) (b i)

/-! ## 4. Main binomial product lower bound for valid gap words -/

/-- Main bridge theorem: for any inventory `b : ℕ → ℕ` on `1..N` and threshold `T = N + 1`,
    with `G_i = ∑_{j=1}^N b j - ∑_{j=1}^{i-1} b j - ∑_{j=1}^{N-i} b j`,
    the product of binomial coefficients `∏_{i=1}^N choose(G_i, b_i)` is at most
    the number of valid unlabelled gap words `Adjacency.validWords (N + 1) (Adjacency.inventoryList b N)`. -/
theorem prod_choose_le_validWords_length (b : ℕ → ℕ) (N : ℕ) :
    (∏ i ∈ Icc 1 N, (gapCount b N i).choose (b i)) ≤
      (Adjacency.validWords (N + 1) (Adjacency.inventoryList b N)).length := by
  apply Nat.le_of_mul_le_mul_right _ (invFact_pos b N)
  rw [Adjacency.inventory_count_mul_eq_adjProduct (N + 1) b N,
    invFact_eq_prod_factorial b N, ← Finset.prod_mul_distrib]
  have hrew :
      (∏ i ∈ Icc 1 N, (gapCount b N i).choose (b i) * (b i).factorial) =
        ∏ i ∈ Icc 1 N, (gapCount b N i).descFactorial (b i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  rw [hrew]
  exact prod_descFactorial_le_adjProduct b N

/-- Unfolded form of `prod_choose_le_validWords_length` with the explicit natural-subtraction
    formula for `G_i`. -/
theorem prod_choose_le_validWords_length_explicit (b : ℕ → ℕ) (N : ℕ) :
    (∏ i ∈ Icc 1 N,
        ((∑ j ∈ Icc 1 N, b j) - (∑ j ∈ Icc 1 (i - 1), b j) -
          (∑ j ∈ Icc 1 (N - i), b j)).choose (b i)) ≤
      (Adjacency.validWords (N + 1) (Adjacency.inventoryList b N)).length :=
  prod_choose_le_validWords_length b N

#print axioms adjProduct_inventoryList_eq_prod_descFactorial
#print axioms prod_descFactorial_le_adjProduct
#print axioms prod_choose_le_validWords_length
#print axioms prod_choose_le_validWords_length_explicit

end InventoryCount
