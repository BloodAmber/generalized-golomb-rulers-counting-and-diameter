import Counting.Exact.ShortOrbit
namespace LMTransfer
open Greedy Finset

lemma big {g : List ℕ} {m : ℕ} (h : ∀ x ∈ g, m < x) :
    ∀ d ∈ segSums g, m < d := by
  induction g with
  | nil => simp [segSums]
  | cons x g ih =>
    intro d hd
    have hx := h x (by simp)
    rw [segSums,List.mem_append] at hd
    rcases hd with hd|hd
    · simp only [prefixSums,List.mem_cons,List.mem_map] at hd
      rcases hd with rfl|⟨_,_,rfl⟩ <;> omega
    · exact ih (fun y hy => h y (by simp [hy])) _ hd

theorem witness (m : ℕ) : 0 < N m (m*(m+1)) := by
  let g := List.replicate m (m+1)
  have hg : ∀ x ∈ g, m < x := by
    intro x hx
    exact (List.mem_replicate.mp hx).2.symm ▸ Nat.lt_succ_self m
  have hp : ∀ x ∈ g, 0 < x := fun x hx => lt_of_le_of_lt (Nat.zero_le _) (hg x hx)
  have hl : g.length = m := by simp [g]
  rw [size,card_pos]
  refine ⟨g,mem_layer.mpr ⟨⟨hp,hl,fun d => ?_⟩,by simp [g,List.sum_replicate]⟩⟩
  by_cases hd : d ∈ segSums g
  · have := big hg d hd
    have := short_bound hp d
    unfold lmCap
    omega
  · simp [List.count_eq_zero_of_not_mem hd]

end LMTransfer
#print axioms LMTransfer.witness
