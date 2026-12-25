import Counting.Complements.ComplementLaw

namespace ComplementPairs.Stage
open Adjacency

def stage (T x : ℕ) := min x (T - x)

theorem high_order_mergeOrder (T : ℕ) :
    ∀ (ls hs : List Item),
      (∀ x ∈ ls, 2 * x.1 < T) →
      hs.Pairwise (fun a b => a.1 ≤ b.1) →
      (mergeOrder T ls hs).Pairwise (fun x y => 2 * x.1 ≥ T → 2 * y.1 ≥ T → x.1 ≤ y.1)
  | [], hs, _, hhs_inc => by
    simp only [mergeOrder]
    exact hhs_inc.imp (fun h _ _ => h)
  | l :: ls, [], hlow, _ => by
    simp only [mergeOrder]
    induction ls generalizing l with
    | nil => exact List.pairwise_singleton _ _
    | cons l' ls' ih =>
      rw [List.pairwise_cons]
      refine ⟨?_, ih l' (fun x hx => hlow x (by simp [hx]))⟩
      intro y _ hl _
      have := hlow l (by simp)
      omega
  | l :: ls, h :: hs, hlow, hhs_inc => by
    rw [mergeOrder]
    rw [List.pairwise_cons] at hhs_inc
    split
    · rw [List.pairwise_cons]
      refine ⟨?_, high_order_mergeOrder T ls (h :: hs)
        (fun x hx => hlow x (by simp [hx])) (List.pairwise_cons.mpr hhs_inc)⟩
      intro y _ hl_high _
      have := hlow l (by simp)
      omega
    · rw [List.pairwise_cons]
      refine ⟨?_, high_order_mergeOrder T (l :: ls) hs hlow hhs_inc.2⟩
      intro y hy _ hy_high
      have hy' := (mergeOrder_perm T (l :: ls) hs).mem_iff.mp hy
      rw [List.mem_append] at hy'
      rcases hy' with hyls | hyhs
      · have := hlow y hyls
        omega
      · exact hhs_inc.1 y hyhs
termination_by ls hs => ls.length + hs.length

theorem high_order (T : ℕ) {ws : List ℕ} (hs : ws.Pairwise (· ≤ ·)) :
    (mkOrder T ws).Pairwise (fun x y => 2 * x.1 ≥ T → 2 * y.1 ≥ T → x.1 ≤ y.1) := by
  unfold mkOrder
  have hpw := zipIdx_pairwise_fst hs 0
  refine high_order_mergeOrder T _ _ ?_ ?_
  · intro x hx
    rw [List.mem_reverse, List.mem_filter] at hx
    simpa using hx.2
  · exact hpw.filter _

private lemma validOrder_pairwise {T : ℕ} :
    ∀ {l : List Item}, ValidOrder T l → l.Pairwise (fun x y => x.1 + y.1 ≥ T ↔ 2 * y.1 ≥ T)
  | [], _ => List.Pairwise.nil
  | _ :: _, ⟨h1, h2⟩ => List.pairwise_cons.mpr ⟨h1, validOrder_pairwise h2⟩

private lemma pairwise_and {α : Type*} {R S : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → l.Pairwise S → l.Pairwise (fun x y => R x y ∧ S x y)
  | [], _, _ => List.Pairwise.nil
  | _ :: _, hr, hs => by
    rw [List.pairwise_cons] at hr hs ⊢
    exact ⟨fun y hy => ⟨hr.1 y hy, hs.1 y hy⟩, pairwise_and hr.2 hs.2⟩

theorem sorted {T : ℕ} {ws : List ℕ} (hs : ws.Pairwise (· ≤ ·)) :
    (mkOrder T ws).Pairwise (fun x y => stage T y.1 ≤ stage T x.1) := by
  have hv := validOrder_pairwise (validOrder_mkOrder T hs)
  have hl := Sharpness.low_order T hs
  have hh := high_order T hs
  exact (pairwise_and (pairwise_and hv hl) hh).imp fun {x y} ⟨⟨hxy, hlow⟩, hhigh⟩ => by
    simp only [stage]
    by_cases hx : 2 * x.1 < T <;> by_cases hy : 2 * y.1 < T
    · have := hlow hx hy; omega
    · have := hxy.mpr (by omega); omega
    · have : ¬ (x.1 + y.1 ≥ T) := fun h => by have := hxy.mp h; omega
      omega
    · have := hhigh (by omega) (by omega); omega

end ComplementPairs.Stage

#print axioms ComplementPairs.Stage.sorted
