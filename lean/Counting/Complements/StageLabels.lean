import Counting.Complements.StageProduct

namespace ComplementPairs.Stage
open Adjacency Finset

private lemma sum_map_ite_bool {α : Type} (L : List α) (P : α → Bool) :
    (L.map (fun l => if P l then (1 : ℝ) else 0)).sum = ((L.filter P).length : ℝ) := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
    cases h : P a <;> simp [add_comm]

private lemma sum_map_finset_sum {α β : Type} (L : List α) (s : Finset β) (f : β → α → ℝ) :
    (L.map (fun p => ∑ b ∈ s, f b p)).sum = ∑ b ∈ s, (L.map (f b)).sum := by
  induction L with
  | nil => simp
  | cons a l ih => simp [ih, Finset.sum_add_distrib]

private lemma sum_map_mul_const' {α : Type} (L : List α) (f : α → ℝ) (c : ℝ) :
    (L.map (fun p => f p * c)).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons a l ih => simp [ih, add_mul, add_comm]

private lemma length_filter_beq_of_nodup {α : Type} [BEq α] [LawfulBEq α] {L : List α}
    (hnd : L.Nodup) {x : α} (hx : x ∈ L) :
    (L.filter (fun u => u == x)).length = 1 := by
  induction L with
  | nil => cases hx
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    rw [List.filter_cons]
    rcases List.mem_cons.mp hx with rfl | hxl
    · have hnil : l.filter (fun u => u == x) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu
        simp [ne_of_mem_of_not_mem hu hnd.1]
      simp [hnil]
    · have hne : a ≠ x := fun h => hnd.1 (h ▸ hxl)
      simp [hne, ih hnd.2 hxl]

theorem forget {T : ℕ} {ws : List ℕ} (hs : ws.Pairwise (· ≤ ·)) (P : List ℕ → Bool) :
    avg (buildValid T (mkOrder T ws)) (fun l => if P (l.map Prod.fst) then (1 : ℝ) else 0) =
      (((validWords T ws).filter P).length : ℝ) / (validWords T ws).length := by
  unfold avg
  rw [sum_map_ite_bool]
  change (((validPerms T ws).filter (fun l => P (l.map Prod.fst))).length : ℝ) /
      ((validPerms T ws).length : ℝ) = _
  have hlen : (validPerms T ws).length = (validWords T ws).length * multiplicityFact ws :=
    (labelled_count_eq_adjProduct T hs).trans (unlabelled_count_mul_eq_adjProduct T hs).symm
  rw [Sharpness.filter_labels T hs P, hlen, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_pos.mpr (multiplicityFact_pos ws)).ne'

theorem avg_labels {T : ℕ} {ws : List ℕ} (hs : ws.Pairwise (· ≤ ·)) (F : List ℕ → ℝ) :
    avg (buildValid T (mkOrder T ws)) (fun l => F (l.map Prod.fst)) =
      avg (validWords T ws) F := by
  let W := validWords T ws
  have hnd : W.Nodup := nodup_validWords T ws
  have hmem : ∀ l ∈ buildValid T (mkOrder T ws), l.map Prod.fst ∈ W := by
    intro l hl
    have ⟨hp, ha⟩ := (mem_validPerms_iff T hs l).mp hl
    rw [mem_validWords_iff T hs]
    exact ⟨by simpa [map_fst_zipIdx] using hp.map Prod.fst, ha⟩
  have hrepr : ∀ l ∈ buildValid T (mkOrder T ws),
      F (l.map Prod.fst) =
        ∑ w ∈ W.toFinset, (if (l.map Prod.fst == w) then (1 : ℝ) else 0) * F w := by
    intro l hl
    have hmem' : l.map Prod.fst ∈ W.toFinset := List.mem_toFinset.mpr (hmem l hl)
    calc
      F (l.map Prod.fst)
          = ∑ w ∈ W.toFinset, if l.map Prod.fst = w then F w else 0 := by
              rw [Finset.sum_ite_eq W.toFinset (l.map Prod.fst) F, if_pos hmem']
      _ = ∑ w ∈ W.toFinset, (if (l.map Prod.fst == w) then (1 : ℝ) else 0) * F w := by
              apply Finset.sum_congr rfl
              intro w _
              by_cases h : l.map Prod.fst = w <;> simp [h]
  have hcongr : avg (buildValid T (mkOrder T ws)) (fun l => F (l.map Prod.fst)) =
      avg (buildValid T (mkOrder T ws))
        (fun l => ∑ w ∈ W.toFinset, (if (l.map Prod.fst == w) then (1 : ℝ) else 0) * F w) := by
    simp only [avg, List.map_congr_left hrepr]
  rw [hcongr]
  have havg_sum : avg (buildValid T (mkOrder T ws))
        (fun l => ∑ w ∈ W.toFinset, (if (l.map Prod.fst == w) then (1 : ℝ) else 0) * F w) =
      ∑ w ∈ W.toFinset,
        avg (buildValid T (mkOrder T ws))
          (fun l => (if (l.map Prod.fst == w) then (1 : ℝ) else 0) * F w) := by
    unfold avg
    rw [sum_map_finset_sum, Finset.sum_div]
  rw [havg_sum]
  have hterm : ∀ w ∈ W.toFinset,
      avg (buildValid T (mkOrder T ws))
          (fun l => (if (l.map Prod.fst == w) then (1 : ℝ) else 0) * F w) =
        F w / (W.length : ℝ) := by
    intro w hw
    have hmul : avg (buildValid T (mkOrder T ws))
          (fun l => (if (l.map Prod.fst == w) then (1 : ℝ) else 0) * F w) =
        avg (buildValid T (mkOrder T ws))
          (fun l => if (l.map Prod.fst == w) then (1 : ℝ) else 0) * F w := by
      unfold avg
      rw [sum_map_mul_const', mul_div_right_comm]
    rw [hmul, forget hs (fun u => u == w)]
    have hcnt : ((validWords T ws).filter (fun u => u == w)).length = 1 :=
      length_filter_beq_of_nodup hnd (List.mem_toFinset.mp hw)
    rw [hcnt]
    simp [W, div_eq_mul_inv, mul_comm]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  unfold avg
  congr 1
  exact List.sum_toFinset F hnd

end ComplementPairs.Stage

#print axioms ComplementPairs.Stage.forget
#print axioms ComplementPairs.Stage.avg_labels
