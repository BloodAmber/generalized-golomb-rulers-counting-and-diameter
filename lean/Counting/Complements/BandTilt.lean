import Counting.Complements.BandLaw
import Counting.Complements.StableResidual

namespace ComplementPairs.Stage.Threshold
open Adjacency Greedy Finset Real
noncomputable section

abbrev WordTest := List ℕ → ℝ

def biased (T : ℕ) (ws : List ℕ) (z : ℝ) (f : WordTest) : ℝ :=
  avg (validWords T ws) (fun w => z ^ excess T (ws.count T) w * f w) /
  avg (validWords T ws) (fun w => z ^ excess T (ws.count T) w)

def colZero (T : ℕ) (A : ℕ → ℕ → ℕ) := ∑ j ∈ range (T/2+1), A j 0

variable {T c : ℕ} {ws : List ℕ}

lemma split_excess (ht : 0 < T) (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    {w : List ℕ} (hw : w ∈ validWords T ws) :
    excess T (ws.count T) w = colZero T (rightRows T c w) + colZero T (leftRows T c w) := by
  obtain ⟨he,ha⟩ := (mem_validWords_iff T hs w).mp hw
  have h := row_sum (k:=0) (by omega : 2*0 < T) (fun y hy => hp y (he.mem_iff.mp hy)) ha
  simp only [Nat.add_zero] at h
  rw [excess,h,he.count_eq,Nat.add_sub_cancel_left,colZero,colZero,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [rightRows,leftRows]
  split_ifs <;> omega

theorem biased_separation (hc : 0 < c) (hu : c ≤ T/2)
    (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (hn : 0 < (validWords T ws).length) (z : ℝ) (F G : ArrayTest) :
    biased T ws z (fun w => F (rightRows T c w) * G (leftRows T c w)) =
    biased T ws z (fun w => F (rightRows T c w)) *
      biased T ws z (fun w => G (leftRows T c w)) := by
  let W : ArrayTest := fun A => z ^ colZero T A
  let R := fun f : ArrayTest => avg (validWords T ws) (fun w => W (rightRows T c w) * f (rightRows T c w))
  let L := fun f : ArrayTest => avg (validWords T ws) (fun w => W (leftRows T c w) * f (leftRows T c w))
  have aux (f g : ArrayTest) :
      avg (validWords T ws) (fun w => z ^ excess T (ws.count T) w *
        (f (rightRows T c w) * g (leftRows T c w))) = R f * L g := by
    refine Eq.trans ?_ (separated_rows hc hu hs hp hn
      (fun A => W A * f A) (fun A => W A * g A))
    apply avg_congr
    intro w hw
    rw [split_excess (c:=c) (by omega) hs hp hw,pow_add]
    unfold W
    ring
  have h0 := aux (fun _ => 1) (fun _ => 1)
  have h1 := aux F (fun _ => 1)
  have h2 := aux (fun _ => 1) G
  simp only [mul_one,one_mul] at h0 h1 h2
  unfold biased
  rw [aux F G,h0,h1,h2]
  by_cases h : R (fun _ => 1) * L (fun _ => 1) = 0
  · rw [h]; simp
  rw [← mul_div_mul_comm]
  rw [div_eq_div_iff h (mul_ne_zero h h)]
  ring

end
end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.biased_separation
