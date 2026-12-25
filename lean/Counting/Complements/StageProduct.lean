import Counting.Complements.ComplementLaw

namespace ComplementPairs.Stage
open Finset

noncomputable def avg {α : Type} (L : List α) (f : α → ℝ) := (L.map f).sum / L.length

private lemma sum_map_div {α : Type} (L : List α) (f : α → ℝ) (c : ℝ) :
    (L.map (fun p => f p / c)).sum = (L.map f).sum / c := by
  induction L with
  | nil => simp
  | cons a l ih => simp [ih, add_div]

private lemma sum_map_mul_const {α : Type} (L : List α) (f : α → ℝ) (c : ℝ) :
    (L.map (fun p => f p * c)).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons a l ih => simp [ih, add_mul, add_comm]

private lemma sum_map_const {α : Type} (L : List α) (c : ℝ) :
    (L.map (fun _ => c)).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons a l ih => simp [ih, add_mul, add_comm]

private lemma avg_congr {α : Type} {L : List α} {f g : α → ℝ} (h : ∀ p ∈ L, f p = g p) :
    avg L f = avg L g := by
  simp only [avg, List.map_congr_left h]

private lemma avg_const {α : Type} {L : List α} (hl : 0 < L.length) (c : ℝ) :
    avg L (fun _ => c) = c := by
  unfold avg
  rw [sum_map_const, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hl).ne']

private lemma avg_mul_const {α : Type} (L : List α) (f : α → ℝ) (c : ℝ) :
    avg L (fun p => f p * c) = avg L f * c := by
  unfold avg
  rw [sum_map_mul_const, mul_div_right_comm]

private lemma length_flatMap_const {α : Type} {L : List α} {child : α → List α} {n : ℕ}
    (hc : ∀ p ∈ L, (child p).length = n) :
    (L.flatMap child).length = L.length * n := by
  induction L with
  | nil => simp
  | cons a l ih =>
    have ha : (child a).length = n := hc a (by simp)
    have hl : ∀ p ∈ l, (child p).length = n := fun p hp => hc p (by simp [hp])
    simp [List.flatMap_cons, ha, ih hl, Nat.succ_mul, Nat.add_comm]

private lemma sum_map_flatMap {α : Type} (L : List α) (child : α → List α) (f : α → ℝ) :
    ((L.flatMap child).map f).sum = (L.map (fun p => ((child p).map f).sum)).sum := by
  induction L with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem avg_flat {α : Type} {L : List α} {child : α → List α} {n : ℕ}
    (hc : ∀ p ∈ L, (child p).length = n) (f : α → ℝ) :
    avg (L.flatMap child) f = avg L (fun p => avg (child p) f) := by
  unfold avg
  rw [sum_map_flatMap, length_flatMap_const hc, Nat.cast_mul]
  have hmap : L.map (fun p => ((child p).map f).sum / ((child p).length : ℝ)) =
      L.map (fun p => ((child p).map f).sum / (n : ℝ)) :=
    List.map_congr_left (fun p hp => by rw [hc p hp])
  rw [hmap, sum_map_div, div_div, mul_comm (n : ℝ)]

theorem avg_prod {α : Type} {L : List α} (hl : 0 < L.length) (S : Finset ℕ) (a : ℕ)
    (F : ℕ → α → ℝ) (hh : ∀ i ∈ S, i ≠ a → ∀ x ∈ L, ∀ y ∈ L, F i x = F i y) :
    avg L (fun p => ∏ i ∈ S, F i p) = ∏ i ∈ S, avg L (F i) := by
  obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil L (List.ne_nil_of_length_pos hl)
  have hconst : ∀ i ∈ S, i ≠ a → avg L (F i) = F i x₀ := fun i hi hia => by
    rw [avg_congr (fun p hp => hh i hi hia p hp x₀ hx₀), avg_const hl]
  by_cases ha : a ∈ S
  · have hlhs : avg L (fun p => ∏ i ∈ S, F i p) =
        avg L (fun p => F a p * ∏ i ∈ S.erase a, F i x₀) := by
      apply avg_congr
      intro p hp
      rw [← Finset.mul_prod_erase S (fun i => F i p) ha]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      exact hh i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi) p hp x₀ hx₀
    rw [hlhs, avg_mul_const, ← Finset.mul_prod_erase S (fun i => avg L (F i)) ha]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    exact (hconst i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)).symm
  · have hlhs : avg L (fun p => ∏ i ∈ S, F i p) =
        avg L (fun _ => ∏ i ∈ S, F i x₀) := by
      apply avg_congr
      intro p hp
      apply Finset.prod_congr rfl
      intro i hi
      exact hh i hi (fun h => ha (h ▸ hi)) p hp x₀ hx₀
    rw [hlhs, avg_const hl]
    apply Finset.prod_congr rfl
    intro i hi
    exact (hconst i hi (fun h => ha (h ▸ hi))).symm

end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.avg_flat
#print axioms ComplementPairs.Stage.avg_prod
