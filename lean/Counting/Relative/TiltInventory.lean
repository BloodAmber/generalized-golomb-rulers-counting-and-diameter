import Counting.Relative.TiltTree
namespace RulerInterval.Relative
open Greedy Saturation Finset LMTransfer

def partialWords (H m S : ℕ) := words H m S (state H [])

lemma partial_eq (H m S : ℕ) : short H m S = (partialWords H m S).card :=
  count_eq _ _ _ _

lemma same_list {H : ℕ} (n t j : ℕ) (hj : j ≤ H) :
    greedyList (capTo n H) j t = greedyList lmCap j t := by
  have hg : greedyPrefix (capTo n H) j = greedyPrefix lmCap j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [greedyPrefix,greedyPrefix,ih (by omega),capTo,if_pos hj]
  rw [greedyList,greedyList,hg]

theorem partial_structure {H K t m : ℕ} {g : List ℕ} (hh : K+1 ≤ H)
    (hm : m = K*(K+1)/2+t)
    (hg : g ∈ partialWords H m (greedySum lmCap (K+1) t)) :
    g ∈ tree K m ∧ g.Perm (greedyList lmCap (K+1) t) := by
  obtain ⟨hp,hl,hc,hs⟩ := (short_words _ _ _ _).mp hg
  let f := capTo m H
  have he := same_list m t (K+1) hh
  have hn : g.length = cap f (K+1)+t := by
    rw [← greedyList_length,show greedyList f (K+1) t = _ from he,
      greedyList_length,cap_lmCap_eq,hl,hm]
  have hsum : g.sum = greedySum f (K+1) t := by
    rw [← greedyList_sum,show greedyList f (K+1) t = _ from he,greedyList_sum,hs]
  have hv (d : ℕ) : (segSums g).count d ≤ f d := by
    unfold f capTo
    split
    · exact hc d ‹_›
    · exact (short_bound hp d).trans_eq hl
  have hperm := (greedy_eq_iff_perm_of_segSums f (K+1) t g hp hv hn).mp hsum
  rw [show greedyList f (K+1) t = _ from he] at hperm
  refine ⟨mem_tree.mpr ⟨hl,?_,adjSumGe_of_greedy_eq f (K+1) t g hp hv hn hsum⟩,hperm⟩
  intro x hx
  have h : 0 < (greedyList lmCap (K+1) t).count x :=
    List.count_pos_iff.mpr (hperm.mem_iff.mp hx)
  rw [greedyList_count,greedyCount] at h
  unfold lmCap at h
  split_ifs at h <;> omega

end RulerInterval.Relative
#print axioms RulerInterval.Relative.partial_structure
