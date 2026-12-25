import Counting.Complements.StageHits
import Foundations.Greedy

namespace ComplementPairs.Stage
open Finset Adjacency Greedy

private lemma prefixSums_pos {l : List ℕ} (hp : ∀ x ∈ l, 0 < x) :
    ∀ s ∈ prefixSums l, 0 < s := by
  cases l with
  | nil => simp [prefixSums]
  | cons x xs =>
    intro s hs
    simp only [prefixSums, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨t, _, rfl⟩
    · exact hp s (List.mem_cons_self ..)
    · have hx : 0 < x := hp x (List.mem_cons_self ..)
      omega

private lemma pair_sum_indicator {T a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∑ i ∈ Icc 1 (T / 2),
      ((if a = i ∧ b = T - i then 1 else 0) +
        if 2 * i = T then 0 else if a = T - i ∧ b = i then 1 else 0) =
    if a + b = T then 1 else 0 := by
  by_cases h : a + b = T
  · rw [if_pos h]
    have hm_mem : min a b ∈ Icc 1 (T / 2) := by
      simp only [mem_Icc]
      omega
    rw [Finset.sum_eq_single_of_mem (min a b) hm_mem]
    · by_cases hab : a = b
      · subst hab
        have h2 : 2 * a = T := by omega
        have hsub : T - a = a := by omega
        simp [h2, hsub]
      · by_cases hlt : a < b
        · have hmin : min a b = a := Nat.min_eq_left (Nat.le_of_lt hlt)
          have h2 : 2 * a ≠ T := by omega
          have hsub : T - a = b := by omega
          simp [hmin, h2, hsub, hab]
        · have hmin : min a b = b := Nat.min_eq_right (by omega)
          have h2 : 2 * b ≠ T := by omega
          have hsub : T - b = a := by omega
          simp [hmin, h2, hsub, hab]
    · intro i hi hne
      simp only [mem_Icc] at hi
      have h1 : ¬ (a = i ∧ b = T - i) := by omega
      have h2 : ¬ (a = T - i ∧ b = i) := by omega
      simp [h1, h2]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    simp only [mem_Icc] at hi
    have h1 : ¬ (a = i ∧ b = T - i) := by omega
    have h2 : ¬ (a = T - i ∧ b = i) := by omega
    simp [h1, h2]

theorem distance {T : ℕ} {w : List ℕ} (hp : ∀ x ∈ w, 0 < x) (ha : AdjOk T w) :
    (segSums w).count T =
      w.count T +
        ∑ i ∈ Icc 1 (T / 2),
          (edges i (T - i) w + if 2 * i = T then 0 else edges (T - i) i w) := by
  match w with
  | [] =>
    simp [segSums, edges]
  | [a] =>
    simp [segSums, prefixSums, edges]
  | a :: b :: rest =>
    have ha_pos : 0 < a := hp a (by simp)
    have hb_pos : 0 < b := hp b (by simp)
    have hrest_pos : ∀ x ∈ rest, 0 < x := fun x hx => hp x (by simp [hx])
    have htail_pos : ∀ x ∈ b :: rest, 0 < x := fun x hx => hp x (by simp [hx])
    obtain ⟨hab, htail_adj⟩ := ha
    have ih := distance htail_pos htail_adj
    have htail_zero :
        (((prefixSums rest).map (b + ·)).map (a + ·)).count T = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      simp only [List.mem_map] at hmem
      rcases hmem with ⟨_, ⟨s, hs, rfl⟩, hsum⟩
      have hs_pos : 0 < s := prefixSums_pos hrest_pos s hs
      omega
    have hseg :
        (segSums (a :: b :: rest)).count T =
          (if a = T then 1 else 0) + (if a + b = T then 1 else 0) +
            (segSums (b :: rest)).count T := by
      simp only [segSums, prefixSums, List.map_cons, List.cons_append, List.count_cons,
        List.count_append, htail_zero, beq_iff_eq]
      omega
    have hstep :
        ∑ i ∈ Icc 1 (T / 2),
            (edges i (T - i) (a :: b :: rest) +
              if 2 * i = T then 0 else edges (T - i) i (a :: b :: rest)) =
          (if a + b = T then 1 else 0) +
            ∑ i ∈ Icc 1 (T / 2),
              (edges i (T - i) (b :: rest) +
                if 2 * i = T then 0 else edges (T - i) i (b :: rest)) := by
      rw [← pair_sum_indicator ha_pos hb_pos, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [edges]
      split_ifs <;> omega
    have hcount :
        (a :: b :: rest).count T = (if a = T then 1 else 0) + (b :: rest).count T := by
      simp only [List.count_cons, beq_iff_eq]
      omega
    rw [hseg, ih, hstep, hcount]
    omega

end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.distance
