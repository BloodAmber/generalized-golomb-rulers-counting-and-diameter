import Foundations.Saturation

/-
  Exact update formula for `(segSums (g ++ [x])).count d` when appending a single
  gap `x` to a positive gap list `g`.
-/

namespace Saturation

open Greedy
open Classical

/-- All segment sums of `g ++ [x]` that end at the appended element `x`:
    for each suffix of `g` (including the empty suffix), its sum plus `x`. -/
def suffixSumsPlus (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: as => ((a :: as).sum + x) :: suffixSumsPlus x as

theorem prefixSums_append_singleton (g : List Nat) (x : Nat) :
    prefixSums (g ++ [x]) = prefixSums g ++ [g.sum + x] := by
  induction g with
  | nil => simp [prefixSums]
  | cons a as ih =>
    simp [prefixSums, ih, List.map_append, Nat.add_assoc]

theorem segSums_append_singleton_perm (g : List Nat) (x : Nat) :
    (segSums (g ++ [x])).Perm (segSums g ++ suffixSumsPlus x g) := by
  induction g with
  | nil =>
    simp [segSums, prefixSums, suffixSumsPlus]
  | cons a as ih =>
    simp only [List.cons_append, segSums, suffixSumsPlus]
    rw [show a :: (as ++ [x]) = (a :: as) ++ [x] from rfl, prefixSums_append_singleton]
    have h1 :
        ((prefixSums (a :: as) ++ [(a :: as).sum + x]) ++ segSums (as ++ [x])).Perm
          ((prefixSums (a :: as) ++ [(a :: as).sum + x]) ++ (segSums as ++ suffixSumsPlus x as)) :=
      List.Perm.append_left _ ih
    have h2 :
        ((prefixSums (a :: as) ++ [(a :: as).sum + x]) ++ (segSums as ++ suffixSumsPlus x as)).Perm
          ((prefixSums (a :: as) ++ segSums as) ++ (((a :: as).sum + x) :: suffixSumsPlus x as)) := by
      have ha :
          ((prefixSums (a :: as) ++ [(a :: as).sum + x]) ++ (segSums as ++ suffixSumsPlus x as)).Perm
            (prefixSums (a :: as) ++ (([(a :: as).sum + x] ++ segSums as) ++ suffixSumsPlus x as)) := by
        simp [List.append_assoc]
      have hb :
          (prefixSums (a :: as) ++ (([(a :: as).sum + x] ++ segSums as) ++ suffixSumsPlus x as)).Perm
            (prefixSums (a :: as) ++ ((segSums as ++ [(a :: as).sum + x]) ++ suffixSumsPlus x as)) :=
        List.Perm.append_left _ (List.Perm.append_right _ List.perm_append_comm)
      have hc :
          (prefixSums (a :: as) ++ ((segSums as ++ [(a :: as).sum + x]) ++ suffixSumsPlus x as)).Perm
            ((prefixSums (a :: as) ++ segSums as) ++ (((a :: as).sum + x) :: suffixSumsPlus x as)) := by
        simp [List.append_assoc]
      exact ha.trans (hb.trans hc)
    exact h1.trans h2

private theorem suffixSumsPlus_le (x : Nat) :
    ∀ {g : List Nat} {s : Nat}, s ∈ suffixSumsPlus x g → s ≤ g.sum + x
  | [], s, hs => by
    simp [suffixSumsPlus] at hs
    omega
  | a :: as, s, hs => by
    simp only [suffixSumsPlus, List.mem_cons] at hs
    rcases hs with rfl | hmem
    · exact Nat.le_refl _
    · have hle := suffixSumsPlus_le x hmem
      simp [List.sum_cons]
      omega

theorem suffixSumsPlus_nodup (x : Nat) :
    ∀ {g : List Nat}, (∀ y ∈ g, 0 < y) → (suffixSumsPlus x g).Nodup
  | [], _ => by
    simp [suffixSumsPlus]
  | a :: as, hp => by
    simp only [suffixSumsPlus, List.nodup_cons]
    refine ⟨?_, suffixSumsPlus_nodup x (fun y hy => hp y (List.mem_cons_of_mem a hy))⟩
    intro hmem
    have hle := suffixSumsPlus_le x hmem
    have ha : 0 < a := hp a (List.mem_cons_self ..)
    simp [List.sum_cons] at hle
    omega

private theorem count_eq_ite_of_nodup :
    ∀ {l : List Nat} {d : Nat}, l.Nodup → l.count d = if d ∈ l then 1 else 0
  | [], d, _ => by simp
  | a :: as, d, hnd => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hnotmem, hnd'⟩
    rw [List.count_cons, count_eq_ite_of_nodup hnd']
    by_cases hda : d = a
    · subst hda
      have h0 : ¬ (d ∈ as) := hnotmem
      simp [h0]
    · have hbeq : (a == d) = false := beq_false_of_ne (Ne.symm hda)
      simp [hbeq, hda]

private theorem mem_suffixSumsPlus_iff_drop (x : Nat) :
    ∀ {g : List Nat} {d : Nat},
      d ∈ suffixSumsPlus x g ↔ ∃ i ≤ g.length, (g.drop i).sum + x = d
  | [], d => by
    simp only [suffixSumsPlus, List.mem_singleton, List.length_nil]
    constructor
    · intro h
      exact ⟨0, Nat.le_refl 0, by simp [h]⟩
    · rintro ⟨i, hi, heq⟩
      have hi0 : i = 0 := Nat.le_zero.mp hi
      subst hi0
      simpa using heq.symm
  | a :: as, d => by
    simp only [suffixSumsPlus, List.mem_cons, mem_suffixSumsPlus_iff_drop x, List.length_cons]
    constructor
    · rintro (rfl | ⟨j, hj, heq⟩)
      · exact ⟨0, Nat.zero_le _, by simp⟩
      · exact ⟨j + 1, Nat.succ_le_succ hj, by simpa using heq⟩
    · rintro ⟨i, hi, heq⟩
      cases i with
      | zero =>
        left
        simpa using heq.symm
      | succ j =>
        right
        exact ⟨j, Nat.le_of_succ_le_succ hi, by simpa using heq⟩

private theorem list_sum_append (l₁ l₂ : List Nat) : (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
  induction l₁ with
  | nil => simp
  | cons a as ih =>
    simp [ih]
    omega

private theorem mark_add_drop_sum (g : List Nat) (i : Nat) :
    mark g i + (g.drop i).sum = mark g g.length := by
  unfold mark
  rw [List.take_length]
  have h := congrArg List.sum (List.take_append_drop i g)
  rw [list_sum_append] at h
  exact h

theorem mem_suffixSumsPlus_iff (g : List Nat) (x d : Nat) :
    d ∈ suffixSumsPlus x g ↔ ∃ i ≤ g.length, mark g i + d = mark g g.length + x := by
  rw [mem_suffixSumsPlus_iff_drop]
  constructor
  · rintro ⟨i, hi, heq⟩
    refine ⟨i, hi, ?_⟩
    have hm := mark_add_drop_sum g i
    omega
  · rintro ⟨i, hi, heq⟩
    refine ⟨i, hi, ?_⟩
    have hm := mark_add_drop_sum g i
    omega

theorem count_append_one (g : List Nat) (x d : Nat) (hp : ∀ y ∈ g, 0 < y) :
    (segSums (g ++ [x])).count d =
      (segSums g).count d +
        if (∃ i ≤ g.length, mark g i + d = mark g g.length + x) then 1 else 0 := by
  rw [List.Perm.count_eq (segSums_append_singleton_perm g x), List.count_append]
  rw [count_eq_ite_of_nodup (suffixSumsPlus_nodup x hp)]
  simp only [mem_suffixSumsPlus_iff]

end Saturation

#print axioms Saturation.count_append_one
