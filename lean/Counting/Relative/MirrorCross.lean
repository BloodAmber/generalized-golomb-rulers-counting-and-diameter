import Counting.Relative.MirrorCount

namespace RulerInterval.Relative
open Greedy Finset LMTransfer Marks
variable {m S H : ℕ} {g : List ℕ}

lemma gap_two (hp : ∀ x ∈ g, 0 < x) (h : (segSums g).count 1 = 0) :
    ∀ x ∈ g, 2 ≤ x := by
  induction g with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.forall_mem_cons.mp hp
    rw [segSums,List.count_append] at h
    rw [List.forall_mem_cons]
    refine ⟨?_, ih hl (by omega)⟩
    by_contra! hh
    have : x = 1 := by omega
    rw [this,prefixSums,List.count_cons_self] at h
    omega

/-- At distance d, crossing pairs start at left marks within d of the cut.
The starting marks are separated by at least two. -/
lemma cross_bound (l r : List ℕ) (hl : ∀ x ∈ l, 2 ≤ x) (hr : ∀ x ∈ r, 0 < x) (d : ℕ) :
    2*(segSums (l++r)).count d ≤
      2*(segSums l).count d + 2*(segSums r).count d + min d l.sum := by
  induction l with
  | nil => simp [segSums]
  | cons x l ih =>
    obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp hl
    specialize ih ht
    rw [List.cons_append,segSums,segSums,List.count_append,List.count_append,List.sum_cons]
    by_cases hd : x+l.sum ≤ d
    · have hp : ∀ y ∈ x::(l++r), 0 < y := by
        simp only [List.forall_mem_cons,List.forall_mem_append]
        exact ⟨by omega,fun y hy => by have := ht y hy; omega,hr⟩
      have h1 := single hp d
      split at h1 <;> omega
    · have h0 : d ∉ (prefixSums r).map ((x::l).sum + ·) := by
        simp only [List.mem_map,List.sum_cons]
        rintro ⟨y,_,e⟩
        omega
      have he := prefix_join (x::l) r
      rw [List.cons_append] at he
      rw [he,List.count_append,List.count_eq_zero_of_not_mem h0]
      omega

theorem failed_half (hp : ∀ x ∈ g, 0 < x) (hl : g.length = m) (hr : g.reverse = g)
    (hv : test (8*H) (segSums g)) (hH : 1 ≤ H) {d : ℕ} (hd : 8*H < d)
    (hf : d ≤ (segSums g).count d) :
    H ≤ (segSums (g.take (m/2))).count d := by
  obtain ⟨a,ha,he⟩ := pal_split hl hr
  let l := g.take (m/2)
  have h1 := hv 1 (by omega)
  unfold lmCap at h1
  have ht := gap_two hp (by omega)
  change g = l ++ a ++ l.reverse at he
  rw [he,List.append_assoc] at hp hf
  have hc := cross_bound l (a ++ l.reverse)
    (fun x hx => ht x (List.mem_of_mem_take hx))
    (fun x hx => hp x (List.mem_append_right _ hx)) d
  have hu : (segSums (a++l.reverse)).count d ≤ (segSums l).count d + 1 := by
    rw [← reversed_counts l]
    cases a with
    | nil => simp
    | cons x t =>
      have he' : t = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at ha; omega)
      subst t
      rw [List.cons_append,List.nil_append,segSums,List.count_append]
      have hs := single (g:=x::l.reverse) (fun y hy => hp y
        (List.mem_append_right _ (by simpa using hy))) d
      split at hs <;> omega
  change H ≤ (segSums l).count d
  omega

end RulerInterval.Relative
#print axioms RulerInterval.Relative.failed_half
