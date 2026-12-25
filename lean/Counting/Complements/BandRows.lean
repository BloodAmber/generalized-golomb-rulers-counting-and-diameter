import Counting.Complements.BandEarly
import Counting.Complements.BandState

namespace ComplementPairs.Stage
open Adjacency Finset Greedy

def rowIndex (T a b : ℕ) := min (T/2) (min a b)

def row (T : ℕ) (w : List ℕ) (j k : ℕ) :=
  (if j=k then triples (T+k) w else 0) +
  ∑ a ∈ Ico 1 (T+k), if rowIndex T a (T+k-a) = j then edges a (T+k-a) w else 0

lemma doubles_sum (d : ℕ) (w : List ℕ) (hp : ∀ x ∈ w, 0 < x) :
    doubles d w = ∑ a ∈ Ico 1 d, edges a (d-a) w := by
  match w with
  | [] => simp [doubles,edges]
  | [_] => simp [doubles,edges]
  | x::y::l =>
    rw [doubles,doubles_sum d (y::l) (fun u hu => hp u (by simp [hu]))]
    simp only [edges,Finset.sum_add_distrib]
    congr 1
    have hx := hp x (by simp)
    have hy := hp y (by simp)
    by_cases hh : x+y=d
    · rw [if_pos hh,Finset.sum_eq_single_of_mem x (mem_Ico.mpr (by omega))]
      · exact (if_pos (by omega)).symm
      · intro a _ hne
        exact if_neg (by omega)
    · rw [if_neg hh]
      exact (Finset.sum_eq_zero fun _ _ => if_neg (by omega)).symm

theorem row_sum {T k : ℕ} (hk : 2*k < T) {w : List ℕ} (hp : ∀ x ∈ w, 0 < x)
    (ha : AdjOk T w) : (segSums w).count (T+k) =
    w.count (T+k) + ∑ j ∈ range (T/2+1), row T w j k := by
  rw [short_band (show T+k < 2*T by omega) hp ha, doubles_sum _ _ hp]
  unfold row
  rw [Finset.sum_add_distrib,Finset.sum_comm (s:=range (T/2+1)) (t:=Ico 1 (T+k))]
  have hm : k ∈ range (T/2+1) := mem_range.mpr (by omega)
  have hr (a : ℕ) : rowIndex T a (T+k-a) ∈ range (T/2+1) := by
    rw [mem_range,rowIndex]; omega
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq',if_pos hm,if_pos (hr _)]
  omega

lemma row_early {T c j k : ℕ} (hc : c ≤ T/2) (hj : j < c)
    (hk : 2*k<T) {w : List ℕ} (ha : AdjOk T w) :
    row T (early T c w) j k = row T w j k := by
  unfold row
  congr 1
  · split
    next he => exact early_triples (by omega) (by omega) ha
    rfl
  · apply sum_congr rfl
    intro a h
    rw [mem_Ico] at h
    split
    next hrow =>
      unfold rowIndex at hrow
      refine early_edges (by omega) (by omega) ?_ ?_ (by omega) ha <;> unfold stage <;> omega
    rfl

end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.doubles_sum
#print axioms ComplementPairs.Stage.row_sum
#print axioms ComplementPairs.Stage.row_early
