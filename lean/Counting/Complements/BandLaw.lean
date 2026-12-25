import Counting.Complements.BandTransport
import Counting.Complements.BandRows

namespace ComplementPairs.Stage
open Adjacency Finset
noncomputable section

abbrev ArrayTest := (ℕ → ℕ → ℕ) → ℝ

def leftRows (T c : ℕ) (w : List ℕ) (j k : ℕ) :=
  if j < c ∧ 2*k<T then row T w j k else 0

def rightRows (T c : ℕ) (w : List ℕ) (j k : ℕ) :=
  if c+k ≤ j ∧ 2*k<T then row T w j k else 0

def decode (T c : ℕ) (R : State) (j k : ℕ) :=
  if c+k ≤ j ∧ 2*k<T then
    ∑ a ∈ Ico 1 (T+k), if rowIndex T a (T+k-a) = j then
      ⌊R (fun _ _ => 0) (atom a (T+k-a))⌋₊ else 0
  else 0

lemma left_project {T c : ℕ} (hc : c ≤ T/2) {w : List ℕ} (ha : AdjOk T w) :
    leftRows T c w = leftRows T c (early T c w) := by
  funext j k
  unfold leftRows
  split
  next h => exact (row_early hc h.1 h.2 ha).symm
  rfl

lemma right_project {T c : ℕ} (hc : 0 < c) (w : List ℕ) :
    rightRows T c w = decode T c (state T c w) := by
  funext j k
  unfold rightRows decode
  split
  next h =>
    rw [row,if_neg (by omega : j ≠ k),zero_add]
    apply sum_congr rfl
    intro a ha
    rw [mem_Ico] at ha
    split
    next he =>
      unfold rowIndex at he
      rw [state_edges hc (by unfold stage; omega) (by unfold stage; omega),Nat.floor_natCast]
    rfl
  rfl

/-- Joint independence across a stage cut, simultaneously at every excess below T/2. -/
theorem separated_rows {T c : ℕ} {ws : List ℕ} (hc : 0 < c) (hu : c ≤ T/2)
    (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (hn : 0 < (validWords T ws).length) (F G : ArrayTest) :
    avg (validWords T ws) (fun w => F (rightRows T c w) * G (leftRows T c w)) =
    avg (validWords T ws) (fun w => F (rightRows T c w)) *
      avg (validWords T ws) (fun w => G (leftRows T c w)) := by
  have hh : ∀ w ∈ validWords T ws, leftRows T c w = leftRows T c (early T c w) :=
    fun w hw => left_project hu ((mem_validWords_iff T hs w).mp hw).2
  have h := band_independent hc hs hp hn (fun w => G (leftRows T c w))
    (fun R => F (decode T c R))
  apply Eq.trans _ (h.trans _)
  · apply avg_congr
    intro w hw
    rw [right_project hc,hh w hw]
  · congr 1
    · apply avg_congr
      intro w _
      rw [right_project hc]
    · apply avg_congr
      intro w hw
      exact congrArg G (hh w hw).symm

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.row_sum
#print axioms ComplementPairs.Stage.separated_rows
