import Mathlib.Tactic
import Probability.Euler.TourFiber

noncomputable section
open Classical Finset
namespace TourFiber.Switch
variable {X C : Type} [Fintype X] [DecidableEq X] [DecidableEq C]
variable {c : X → C} (z : C) (A B : Finset X)
local notation "F" => (univ.filter (fun x => c x = z))

def pre (B : Finset X) (p : Maps c c) := B.map p.val.symm.toEmbedding

omit [Fintype X] [DecidableEq X] [DecidableEq C] in
@[simp] lemma mem_pre (p : Maps c c) (x : X) : x ∈ pre B p ↔ p.val x ∈ B := by
  simp [pre, Equiv.symm_apply_eq]

omit [Fintype X] [DecidableEq X] [DecidableEq C] in
@[simp] lemma card_pre (p : Maps c c) : (pre B p).card = B.card := card_map _

def hits (p : Maps c c) := A ∩ pre B p

def swap (p : Maps c c) (x y : X) (h : c x = c y) : Maps c c :=
  ⟨(Equiv.swap x y).trans p.val, fun i => by
    rw [Equiv.trans_apply, p.property]
    by_cases hi : i = x
    · simp [hi,h]
    by_cases hj : i = y
    · simp [hj,h]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]⟩

omit [Fintype X] [DecidableEq C] in
lemma down (p : Maps c c) (x y : X) (h : c x = c y)
    (hx : x ∈ hits A B p) (hy : y ∉ A ∪ pre B p) :
    hits A B (swap p x y h) = (hits A B p).erase x ∧
    x ∈ A \ pre B (swap p x y h) ∧ y ∈ pre B (swap p x y h) \ A := by
  simp only [hits, mem_inter, mem_pre, mem_union, not_or] at hx hy
  refine ⟨?_, ?_⟩
  · ext i
    by_cases hi : i = x
    · simp [hi, hits, swap, hy.2]
    by_cases hj : i = y
    · simp [hj, hits, hy.1]
    simp [hits, hi, swap, Equiv.swap_apply_of_ne_of_ne hi hj]
  · simp [swap, hx, hy]

lemma capacity (p : Maps c c) (hA : ∀ x ∈ A, c x = z) (hB : ∀ x ∈ B, c x = z)
    (hsize : A.card * B.card ≤ (F).card) (hh : 1 ≤ (hits A B p).card) :
    (A.card - 1) * (B.card - 1) ≤ (F \ (A ∪ pre B p)).card := by
  have hsub : A ∪ pre B p ⊆ F := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hx with h|h
    · exact hA x h
    · exact (p.property x).symm.trans (hB _ ((mem_pre B p x).mp h))
  rw [card_sdiff hsub]
  have eq := card_union_add_card_inter A (pre B p)
  rw [card_pre] at eq
  unfold hits at hh
  have h1 := card_le_card (show A ∩ pre B p ⊆ A from inter_subset_left)
  have h2 := card_le_card (show A ∩ pre B p ⊆ pre B p from inter_subset_right)
  rw [card_pre] at h2
  have ha : A.card = A.card - 1 + 1 := by omega
  have hb : B.card = B.card - 1 + 1 := by omega
  rw [ha, hb, Nat.add_mul, Nat.mul_add, one_mul, mul_one] at hsize
  omega

#print axioms capacity

def tail (c : X → C) (k : ℕ) := univ.filter (fun p : Maps c c => k ≤ (hits A B p).card)

def turn (u : (_ : Maps c c) × X × X) : (_ : Maps c c) × X × X :=
  if h : c u.2.1 = c u.2.2 then ⟨swap u.1 u.2.1 u.2.2 h, u.2⟩ else u

omit [Fintype X] in
lemma turn_inv : Function.Involutive (turn (c := c)) := by
  rintro ⟨p,x,y⟩
  by_cases h : c x = c y
  · simp only [turn, dif_pos h]
    congr 1
    apply Subtype.ext
    ext i
    simp [swap]
  · simp [turn,h]


lemma tail_step (hA : ∀ x ∈ A, c x = z) (hB : ∀ x ∈ B, c x = z)
    (hsize : A.card * B.card ≤ (F).card) (k : ℕ) (hk : 1 ≤ k) :
    (tail A B c (k+1)).card * (k+1) ≤ (tail A B c k).card := by
  let R := (A.card - 1) * (B.card - 1)
  let S := (tail A B c (k+1)).sigma fun p => (hits A B p) ×ˢ (F \ (A ∪ pre B p))
  let T := (tail A B c k).sigma fun p => (A \ pre B p) ×ˢ (pre B p \ A)
  rcases (tail A B c (k+1)).eq_empty_or_nonempty with h|⟨p,hp⟩
  · simp [h]
  have pos : 0 < R := by
    have h := (mem_filter.mp hp).2
    unfold hits at h
    have h1 := card_le_card (show A ∩ pre B p ⊆ A from inter_subset_left)
    have h2 := card_le_card (show A ∩ pre B p ⊆ pre B p from inter_subset_right)
    rw [card_pre] at h2
    exact Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ ≤ S.card := by
      rw [mul_assoc, ← smul_eq_mul, ← sum_const, card_sigma]
      refine sum_le_sum fun q hq => ?_
      rw [card_product]
      have h := (mem_filter.mp hq).2
      exact Nat.mul_le_mul h (capacity z A B q hA hB hsize (by omega))
    _ ≤ T.card := by
      refine card_le_card_of_injOn turn ?_ turn_inv.injective.injOn
      rintro ⟨q,x,y⟩ hu
      obtain ⟨hq,hxy⟩ := mem_sigma.mp hu
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      obtain ⟨hyf,hyn⟩ := mem_sdiff.mp hy
      have hc : c x = c y := (hA _ (mem_inter.mp hx).1).trans (mem_filter.mp hyf).2.symm
      obtain ⟨he,h1,h2⟩ := down A B q x y hc hx hyn
      simp only [turn, dif_pos hc]
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_product.mpr ⟨h1,h2⟩⟩
      rw [he, card_erase_of_mem hx]
      exact Nat.le_sub_one_of_lt (mem_filter.mp hq).2
    _ ≤ _ := by
      rw [← smul_eq_mul, ← sum_const, card_sigma]
      refine sum_le_sum fun q hq => ?_
      rw [card_product]
      have h := (mem_filter.mp hq).2
      unfold hits at h
      have h1 := card_sdiff_add_card_inter A (pre B q)
      have h2 := card_sdiff_add_card_inter (pre B q) A
      rw [inter_comm, card_pre] at h2
      exact Nat.mul_le_mul (by omega) (by omega)

#print axioms tail_step

/-- A factorial tail for the intersection of one row with the inverse image
of one column, in a uniform color-preserving permutation. -/
theorem factorial_tail (hA : ∀ x ∈ A, c x = z) (hB : ∀ x ∈ B, c x = z)
    (hsize : A.card * B.card ≤ (F).card) (k : ℕ) :
    (tail A B c k).card * k.factorial ≤ Fintype.card (Maps c c) := by
  induction k with
  | zero => simpa using card_le_univ (tail A B c 0)
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      simpa using card_le_univ (tail A B c 1)
    rw [Nat.factorial_succ, ← mul_assoc]
    exact (Nat.mul_le_mul_right _ (tail_step z A B hA hB hsize k (by omega))).trans ih

#print axioms factorial_tail
end TourFiber.Switch
