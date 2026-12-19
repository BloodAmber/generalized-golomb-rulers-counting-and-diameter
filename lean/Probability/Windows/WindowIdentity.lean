import Probability.Windows.IntervalWindows

namespace RulerInterval
open Real Finset Marks
noncomputable section
variable {r : ℕ}

def atStart (K : ℕ) (u : (Fin r → ℝ) → ℝ) (g : List ℕ) (i : ℕ) :=
  u (fun j => ((g[i+j.val]?.getD 0:ℕ):ℝ)/K)

lemma cumulative_eq (hr : 1 ≤ r) (K : ℕ) (u : (Fin r → ℝ) → ℝ) (g : List ℕ) :
    cumulative (block r (scaled K u)) g.reverse =
      ∑ i ∈ range (g.length+1-r), atStart K u g i := by
  induction g using List.reverseRecOn with
  | nil => simp [cumulative,show 0+1-r=0 by omega]
  | append_singleton g x ih =>
    rw [List.reverse_append,List.reverse_singleton,List.singleton_append,cumulative,ih,
      List.length_append,List.length_singleton]
    by_cases h : r ≤ g.length+1
    · rw [show g.length+1+1-r=(g.length+1-r)+1 by omega,sum_range_succ,add_comm]
      congr 1
      · refine sum_congr rfl fun i hi => ?_
        have := mem_range.mp hi
        unfold atStart
        congr 1
        funext j
        rw [List.getElem?_append_left (by omega)]
      · simp [block,scaled,atStart,h]
    · simp [block,h,show g.length+1-r=0 by omega,show g.length+1+1-r=0 by omega]

lemma average_eq (hr : 1 ≤ r) (K : ℕ) (u : (Fin r → ℝ) → ℝ) (g : List ℕ)
    (hg : r ≤ g.length) :
    average K u g = (∑ i ∈ range (g.length-r+1), atStart K u g i) / ((g.length-r+1:ℕ):ℝ) := by
  rw [average,cumulative_eq hr,show g.length+1-r=g.length-r+1 by omega]

theorem window_identity (hr : 1 ≤ r) (K : ℕ) (u : (Fin r → ℝ) → ℝ)
    (A : Finset ℕ) (a : ℕ) (g : List ℕ) (h : points a g = sorted A)
    (hg : r ≤ g.length) :
    average K u (code A).2 =
      (∑ i ∈ range (g.length-r+1), u (fun j => ((g[i+j.val]?.getD 0:ℕ):ℝ)/K)) /
        ((g.length-r+1:ℕ):ℝ) := by
  have hm : a ∈ sorted A := by rw [← h]; simp [points]
  have hn : A.Nonempty := ⟨a,(mem_sort (r := (· ≤ ·))).mp hm⟩
  have hu := Marks.unique _ _ ((code_spec hn).2.trans h.symm)
  rw [hu]
  exact average_eq hr K u g hg

end
end RulerInterval
#print axioms RulerInterval.window_identity
