import Counting.Optimal.PointCount

open Classical Greedy Saturation LMScale ExactRuler RulerEntropy Finset
namespace Marks

lemma suffix_reverse (g : List ℕ) (x : ℕ) :
    suffixSumsPlus x g = (prefixSums (x::g.reverse)).reverse := by
  induction g with
  | nil => simp [suffixSumsPlus,prefixSums]
  | cons a g ih =>
    rw [suffixSumsPlus,ih,List.reverse_cons,← List.cons_append,
      prefixSums_append_singleton,List.reverse_append]
    simp [add_comm,add_left_comm]

lemma reversed_counts (g : List ℕ) (d : ℕ) :
    (segSums g.reverse).count d = (segSums g).count d := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    rw [List.reverse_cons,(segSums_append_singleton_perm _ _).count_eq,
      List.count_append,ih,suffix_reverse,List.reverse_reverse,List.count_reverse,
      segSums,List.count_append,add_comm]

lemma reversed_min {m : ℕ} {g : List ℕ} (h : Minimal lmCap m g) :
    Minimal lmCap m g.reverse := by
  refine ⟨⟨fun d hd => h.1.1 d (List.mem_reverse.mp hd),by simp [h.1.2.1],
    fun d => ?_⟩,fun l hl => ?_⟩
  · rw [reversed_counts]
    exact h.1.2.2 d
  · rw [List.sum_reverse]
    exact h.2 l hl

lemma from_orbit {m : ℕ} {C : Finset (List ℕ)} (h : C ∈ minima m)
    {A : Finset ℕ} (ha : A ∈ toSets C) :
    ∃ g, Minimal lmCap m g ∧ marks g = A ∧ unoriented g = C := by
  obtain ⟨l,hl,rfl⟩ := h
  change Minimal lmCap m l at hl
  obtain ⟨g,hg,rfl⟩ := mem_image.mp ha
  refine ⟨g,?_,rfl,?_⟩
  · simp [unoriented] at hg
    rcases hg with rfl|rfl
    · exact hl
    · exact reversed_min hl
  · exact (orientation_iff _ _).mpr (by simpa [unoriented] using hg)

lemma gaps_inj {K m : ℕ} : Function.Injective (@gaps m K) := by
  intro f g he
  funext i
  have h := congrArg (fun l => l[i.val]?) he
  simpa [gaps,List.getElem?_ofFn,i.isLt,Fin.ext_iff] using h

#print axioms from_orbit
#print axioms gaps_inj
end Marks
