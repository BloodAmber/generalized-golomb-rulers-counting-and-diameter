import Counting.Exact.ShortWitness

namespace LMTransfer
open Finset Marks

def candidates (m : ℕ) :=
  (range (m*(m+1)+1)).filter fun D => 0 < N m D

lemma candidates_nonempty (m : ℕ) : (candidates m).Nonempty :=
  ⟨m*(m+1), mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _), witness m⟩⟩

/-- Bounded search over spans for a ruler with m+1 marks. -/
def firstSpan (m : ℕ) := (candidates m).min' (candidates_nonempty m)

lemma firstSpan_spec (m : ℕ) :
    0 < N m (firstSpan m) ∧ ∀ d < firstSpan m, N m d = 0 := by
  have hx := mem_filter.mp (min'_mem (candidates m) (candidates_nonempty m))
  change firstSpan m ∈ range (m*(m+1)+1) ∧ 0 < N m (firstSpan m) at hx
  refine ⟨hx.2, fun d hd => ?_⟩
  by_contra h
  exact not_le.mpr hd (min'_le (candidates m) d (mem_filter.mpr
    ⟨mem_range.mpr (hd.trans (mem_range.mp hx.1)),Nat.pos_of_ne_zero h⟩))

theorem firstSpan_least (m : ℕ) :
    IsLeast (diameter '' {A | admissible m A}) (firstSpan m) := by
  obtain ⟨hp,hz⟩ := firstSpan_spec m
  rw [size,card_pos] at hp
  obtain ⟨g,hg⟩ := hp
  obtain ⟨hv,he⟩ := mem_layer.mp hg
  refine ⟨⟨marks g, encode hv, (diam hv.1).trans he⟩, ?_⟩
  rintro _ ⟨A,ha,rfl⟩
  obtain ⟨l,hl,rfl⟩ := decode ha
  rw [diam hl.1]
  by_contra! h
  have hpos : 0 < N m l.sum := by
    rw [size,card_pos]
    exact ⟨l,mem_layer.mpr ⟨hl,rfl⟩⟩
  exact hpos.ne' (hz _ h)

/-- Exact orbit count with no diameter or attainment hypothesis. -/
theorem exact_minimum (m : ℕ) :
    (rulers m).ncard = (N m (firstSpan m) + fixed m (firstSpan m)) / 2 := by
  obtain ⟨hp,hz⟩ := firstSpan_spec m
  rw [optimal_count hp hz]
  omega

/-- Adding a mark increases the least span by at least two. -/
theorem firstSpan_step (m : ℕ) : firstSpan m + 2 ≤ firstSpan (m+1) := by
  have hp := (firstSpan_spec (m+1)).1
  rw [size,card_pos] at hp
  obtain ⟨g,hg⟩ := hp
  obtain ⟨⟨hpos,hlen,hcap⟩,hs⟩ := mem_layer.mp hg
  cases g with
  | nil => simp at hlen
  | cons x g =>
    have hx := hpos x (by simp)
    have h2 : 2 ≤ x := by
      have h := hcap x
      rw [Greedy.segSums,Greedy.prefixSums,List.count_append,List.count_cons_self] at h
      unfold Greedy.lmCap at h
      omega
    have hv : ExactRuler.Valid Greedy.lmCap m g := by
      refine ⟨fun y hy => hpos y (List.mem_cons_of_mem _ hy),by simpa using hlen,fun d => ?_⟩
      specialize hcap d
      rw [Greedy.segSums,List.count_append] at hcap
      omega
    have h := (firstSpan_least m).2 (show diameter (marks g) ∈ diameter '' {A | admissible m A}
      from ⟨marks g,encode hv,rfl⟩)
    rw [diam hv.1] at h
    rw [List.sum_cons] at hs
    omega

end LMTransfer
#print axioms LMTransfer.firstSpan_least
#print axioms LMTransfer.exact_minimum
#print axioms LMTransfer.firstSpan_step
