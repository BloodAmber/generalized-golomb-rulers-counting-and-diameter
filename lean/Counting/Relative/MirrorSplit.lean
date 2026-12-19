import Counting.Relative.SpanUniform

namespace RulerInterval.Relative
open Greedy Finset LMTransfer Marks

def halfCap (d : ℕ) := (d-1)/2

lemma prefix_join (l r : List ℕ) :
    prefixSums (l++r) = prefixSums l ++ (prefixSums r).map (l.sum + ·) := by
  induction l with
  | nil => simp [prefixSums]
  | cons a l ih =>
    simp [prefixSums,ih,List.map_map,Function.comp_def,add_assoc]

lemma join_lower (l r : List ℕ) (d : ℕ) :
    (segSums l).count d + (segSums r).count d ≤ (segSums (l++r)).count d := by
  induction l with
  | nil => simp [segSums]
  | cons a l ih =>
    rw [List.cons_append,segSums,segSums,← List.cons_append,prefix_join]
    simp only [List.count_append]
    omega

lemma wide_join (l r : List ℕ) {d x : ℕ} (hx : d < x) :
    (segSums (l++x::r)).count d = (segSums l).count d + (segSums r).count d := by
  have hn (y : ℕ) : d ∉ (prefixSums (x::r)).map (y + ·) := by
    simp only [List.mem_map,prefixSums,List.mem_cons]
    rintro ⟨a,ha,e⟩
    rcases ha with h|⟨b,_,h⟩ <;> omega
  induction l with
  | nil =>
    have he : d ∉ prefixSums (x::r) := by simpa using hn 0
    simp [segSums,List.count_eq_zero_of_not_mem he]
  | cons a l ih =>
    rw [List.cons_append,segSums,segSums,← List.cons_append,prefix_join]
    simp only [List.count_append,List.count_eq_zero_of_not_mem (hn _)]
    omega

lemma pal_split {g : List ℕ} {m : ℕ} (hl : g.length = m) (hr : g.reverse = g) :
    ∃ mid : List ℕ, mid.length ≤ 1 ∧
      g = g.take (m/2) ++ mid ++ (g.take (m/2)).reverse := by
  refine ⟨(g.take ((m+1)/2)).drop (m/2),by simp only [List.length_drop,List.length_take]; omega,?_⟩
  have h := List.take_append_drop (m/2) (g.take ((m+1)/2))
  rw [List.take_take,min_eq_left (by omega)] at h
  rw [h]
  exact recover_half hl hr

lemma same_middle {l r : List ℕ} (hl : l.length ≤ 1) (he : l.length = r.length)
    (hs : l.sum = r.sum) : l = r := by
  cases l with
  | nil => exact (List.length_eq_zero_iff.mp he.symm).symm
  | cons x l =>
    have h : l = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
    subst l
    cases r with
    | nil => simp at he
    | cons y r =>
      have : r = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons,List.length_nil] at he; omega)
      subst r
      simpa using hs

end RulerInterval.Relative
#print axioms RulerInterval.Relative.wide_join
#print axioms RulerInterval.Relative.pal_split
