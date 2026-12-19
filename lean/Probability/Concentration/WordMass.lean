import Diameter.Scaling.Scaling
import Foundations.Adjacency

/-!
# Stationary Word Mass on Threshold Graphs

Defines the stationary Markov-chain word probability `stationaryMass` for the
threshold-graph transition kernel `RulerScaling.transitionKernel` at threshold
`T = n + 1` with integer inventory `b : ℕ → ℕ`, and proves the exact endpoint
factorization `mass_eq`: for every valid word `w` with inventory `b`,
```
  stationaryMass n b w = (H i * H j / M) * ∏ k ∈ Icc 1 n, (b k / H k ^ 2) ^ (b k)
```
where `i` and `j` are the first and last letters of `w`, `H = tailMass (n + 1) b`,
and `M = totalMass (n + 1) b`.
-/

namespace WordMass

open Finset

/-- Product of Markov transition probabilities along a word `w`. -/
noncomputable def transProd (T : ℕ) (b : ℕ → ℝ) : List ℕ → ℝ
  | [] => 1
  | [_] => 1
  | x :: y :: rest => RulerScaling.transitionKernel T b x y * transProd T b (y :: rest)

/-- Stationary Markov-chain probability mass of a word `w` at threshold `T = n + 1`:
    initial stationary distribution `b / totalMass` times the product of
    `RulerScaling.transitionKernel` along consecutive pairs. -/
noncomputable def stationaryMass (n : ℕ) (b : ℕ → ℕ) : List ℕ → ℝ
  | [] => 0
  | x :: rest =>
    let bR : ℕ → ℝ := fun k => (b k : ℝ)
    (bR x / RulerScaling.totalMass (n + 1) bR) * transProd (n + 1) bR (x :: rest)

lemma prod_map_inventoryList (b : ℕ → ℕ) (f : ℕ → ℝ) :
    ∀ n : ℕ, ((Adjacency.inventoryList b n).map f).prod =
      ∏ k ∈ Icc 1 n, (f k) ^ (b k)
  | 0 => by
    simp [Adjacency.inventoryList]
  | m + 1 => by
    simp only [Adjacency.inventoryList, List.map_append, List.prod_append,
      List.map_replicate, List.prod_replicate]
    rw [prod_map_inventoryList b f m]
    have hset : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hnm : m + 1 ∉ Icc 1 m := by
      simp only [mem_Icc]
      omega
    rw [hset, prod_insert hnm, mul_comm]

lemma mul_transProd_eq (n : ℕ) (bR : ℕ → ℝ)
    (hH_ne : ∀ k ∈ Icc 1 n, RulerScaling.tailMass (n + 1) bR k ≠ 0) :
    ∀ (x : ℕ) (rest : List ℕ),
      (∀ k ∈ x :: rest, k ∈ Icc 1 n) →
      Adjacency.AdjOk (n + 1) (x :: rest) →
      bR x * transProd (n + 1) bR (x :: rest) =
        RulerScaling.tailMass (n + 1) bR x *
        RulerScaling.tailMass (n + 1) bR ((x :: rest).getLast (List.cons_ne_nil x rest)) *
        ((x :: rest).map (fun k => bR k / RulerScaling.tailMass (n + 1) bR k ^ 2)).prod
  | x, [], hmem, _ => by
    have hHx : RulerScaling.tailMass (n + 1) bR x ≠ 0 := hH_ne x (hmem x (by simp))
    simp only [transProd, mul_one, List.getLast_singleton, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    field_simp [hHx]
    ring
  | x, y :: ys, hmem, hAdj => by
    have hx_mem : x ∈ Icc 1 n := hmem x (by simp)
    have hy_mem : y ∈ Icc 1 n := hmem y (by simp)
    have hHx : RulerScaling.tailMass (n + 1) bR x ≠ 0 := hH_ne x hx_mem
    have hHy : RulerScaling.tailMass (n + 1) bR y ≠ 0 := hH_ne y hy_mem
    have hxy : n + 1 ≤ x + y := hAdj.1
    have hAdj' : Adjacency.AdjOk (n + 1) (y :: ys) := hAdj.2
    have hmem' : ∀ k ∈ y :: ys, k ∈ Icc 1 n := fun k hk => hmem k (by simp [hk])
    have hP : RulerScaling.transitionKernel (n + 1) bR x y =
        (bR y / RulerScaling.tailMass (n + 1) bR y) / RulerScaling.tailMass (n + 1) bR x := by
      unfold RulerScaling.transitionKernel RulerScaling.letterMass
      simp only [mem_Icc] at hy_mem
      rw [if_pos hxy, if_pos ⟨hy_mem.1, hy_mem.2⟩]
    have hIH := mul_transProd_eq n bR hH_ne y ys hmem' hAdj'
    have hlast : (x :: y :: ys).getLast (List.cons_ne_nil x (y :: ys)) =
        (y :: ys).getLast (List.cons_ne_nil y ys) := rfl
    simp only [transProd, List.map_cons, List.prod_cons, hlast]
    rw [hP]
    have hrearr :
        bR x * ((bR y / RulerScaling.tailMass (n + 1) bR y) /
          RulerScaling.tailMass (n + 1) bR x * transProd (n + 1) bR (y :: ys)) =
        bR x / (RulerScaling.tailMass (n + 1) bR x * RulerScaling.tailMass (n + 1) bR y) *
          (bR y * transProd (n + 1) bR (y :: ys)) := by
      ring
    rw [hrearr, hIH]
    field_simp [hHx, hHy]
    ring

/-- Exact endpoint factorization of the stationary Markov-chain word mass:
    for every valid word `w` with inventory `b`, there exist `i, j ∈ Icc 1 n`
    (its first and last letters) such that
    `stationaryMass n b w = H i * H j / M * ∏ k ∈ Icc 1 n, (b k / H k ^ 2) ^ (b k)`. -/
theorem mass_eq {n : ℕ} (hn : 1 ≤ n) {b : ℕ → ℕ}
    (hG : ∀ i, 1 ≤ i → i ≤ n → 0 < RulerScaling.excess (n + 1) (fun k => (b k : ℝ)) i)
    (hGb : ∀ i, 1 ≤ i → i < n → (b i : ℝ) < RulerScaling.excess (n + 1) (fun k => (b k : ℝ)) i)
    {w : List ℕ} (hw : w ∈ Adjacency.validWords (n + 1) (Adjacency.inventoryList b n)) :
    ∃ i ∈ Icc 1 n, ∃ j ∈ Icc 1 n,
      stationaryMass n b w =
        RulerScaling.tailMass (n + 1) (fun k => (b k : ℝ)) i *
        RulerScaling.tailMass (n + 1) (fun k => (b k : ℝ)) j /
        RulerScaling.totalMass (n + 1) (fun k => (b k : ℝ)) *
        ∏ k ∈ Icc 1 n,
          ((b k : ℝ) / RulerScaling.tailMass (n + 1) (fun k => (b k : ℝ)) k ^ 2) ^ b k := by
  have hT : 2 ≤ n + 1 := by omega
  have ⟨hwperm, hwAdj⟩ :=
    (Adjacency.mem_validWords_iff (n + 1) (Adjacency.inventoryList_sorted b n) w).mp hw
  have hn_inv : n ∈ Adjacency.inventoryList b n := by
    rw [← List.count_pos_iff, Adjacency.inventoryList_count, if_pos ⟨hn, le_rfl⟩]
    have e := hG n hn le_rfl
    simp only [RulerScaling.excess, RulerScaling.totalMass, RulerScaling.prefixSum,
      Nat.add_sub_cancel, show n + 1 - n - 1 = 0 by omega] at e
    have hsum := Finset.sum_Icc_succ_top (f := fun k => (b k : ℝ))
      (a := 1) (b := n-1) (by omega)
    rw [Nat.sub_add_cancel hn] at hsum
    rw [hsum] at e
    simpa using e
  have h1_w : n ∈ w := hwperm.mem_iff.mpr hn_inv
  cases w with
  | nil => simp at h1_w
  | cons x rest =>
    have hmem : ∀ k ∈ x :: rest, k ∈ Icc 1 n := by
      intro k hk
      have hkinv : k ∈ Adjacency.inventoryList b n := hwperm.mem_iff.mp hk
      exact mem_Icc.mpr (Adjacency.mem_inventoryList_le b hkinv)
    let j := (x :: rest).getLast (List.cons_ne_nil x rest)
    have hx_mem : x ∈ Icc 1 n := hmem x (by simp)
    have hj_mem : j ∈ Icc 1 n := hmem j (List.getLast_mem _)
    refine ⟨x, hx_mem, j, hj_mem, ?_⟩
    let bR : ℕ → ℝ := fun k => (b k : ℝ)
    have hH_ne : ∀ k ∈ Icc 1 n, RulerScaling.tailMass (n + 1) bR k ≠ 0 := by
      intro k hk
      simp only [mem_Icc] at hk
      exact (RulerScaling.tailMass_pos hT hG hGb hk.1 hk.2).ne'
    have hmain := mul_transProd_eq n bR hH_ne x rest hmem hwAdj
    have hprod_perm :
        ((x :: rest).map (fun k => bR k / RulerScaling.tailMass (n + 1) bR k ^ 2)).prod =
        ∏ k ∈ Icc 1 n, (bR k / RulerScaling.tailMass (n + 1) bR k ^ 2) ^ b k := by
      rw [(hwperm.map _).prod_eq, prod_map_inventoryList]
    simp only [stationaryMass]
    change (bR x / RulerScaling.totalMass (n + 1) bR) * transProd (n + 1) bR (x :: rest) =
      RulerScaling.tailMass (n + 1) bR x * RulerScaling.tailMass (n + 1) bR j /
        RulerScaling.totalMass (n + 1) bR *
        ∏ k ∈ Icc 1 n, (bR k / RulerScaling.tailMass (n + 1) bR k ^ 2) ^ b k
    have hdiv :
        (bR x / RulerScaling.totalMass (n + 1) bR) * transProd (n + 1) bR (x :: rest) =
        (bR x * transProd (n + 1) bR (x :: rest)) / RulerScaling.totalMass (n + 1) bR := by
      ring
    rw [hdiv, hmain, hprod_perm]
    ring

end WordMass

#print axioms WordMass.mass_eq
