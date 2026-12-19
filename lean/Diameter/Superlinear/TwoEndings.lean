import Foundations.SegmentEnd
import Foundations.Adjacency

open Greedy Adjacency Saturation
namespace Superlinear

theorem suffix_bound {x d : Nat} {g : List Nat} (h : d ∈ suffixSumsPlus x g) :
    d ≤ g.sum + x := by
  induction g with
  | nil => simp [suffixSumsPlus] at h; simp [h]
  | cons a g ih =>
    rw [suffixSumsPlus,List.mem_cons] at h
    rcases h with h|h
    · omega
    · have := ih h
      rw [List.sum_cons]
      omega

theorem two_endings {T d : Nat} {g : List Nat} (hg : AdjOk T g) :
    ∃ i j : Nat, ∀ x, 0 < x → x < T → d ∈ suffixSumsPlus x g → x = i ∨ x = j := by
  induction g with
  | nil =>
    exact ⟨d,d,by simp [suffixSumsPlus]; intros; omega⟩
  | cons a g ih =>
    by_cases h : d ≤ (a::g).sum
    · obtain ⟨i,j,hij⟩ := ih (by cases g with | nil => trivial | cons => exact hg.2)
      refine ⟨i,j,fun x hx ht hd => hij x hx ht ?_⟩
      rw [suffixSumsPlus,List.mem_cons] at hd
      exact hd.resolve_left (by omega)
    · refine ⟨d-(a::g).sum,d-g.sum,?_⟩
      intro x hx ht hd
      rw [suffixSumsPlus,List.mem_cons] at hd
      rcases hd with hh|hh
      · omega
      cases g with
      | nil =>
        simp [suffixSumsPlus] at hh
        simp [hh]
      | cons b g =>
        have hab : T ≤ a+b := hg.1
        rw [suffixSumsPlus,List.mem_cons] at hh
        rcases hh with he|he
        · omega
        have := suffix_bound he
        simp only [List.sum_cons] at h
        omega

theorem two_increments {T d : Nat} {g : List Nat} (hg : AdjOk T g)
    (hp : ∀ x ∈ g, 0 < x) :
    ∃ i j : Nat, ∀ x, 0 < x → x < T →
      (segSums (g++[x])).count d - (segSums g).count d ≤
        (if x=i then 1 else 0) + (if x=j then 1 else 0) := by
  obtain ⟨i,j,h⟩ := two_endings (d:=d) hg
  refine ⟨i,j,?_⟩
  intro x hx ht
  rw [count_append_one g x d hp]
  split
  next he =>
    have := h x hx ht ((mem_suffixSumsPlus_iff g x d).mpr he)
    split <;> split <;> omega
  · omega

end Superlinear
#print axioms Superlinear.two_increments
