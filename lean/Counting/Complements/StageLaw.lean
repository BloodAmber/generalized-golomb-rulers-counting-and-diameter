import Counting.Complements.StageFactor
import Counting.Complements.StageLabels

namespace ComplementPairs.Stage
open Adjacency Finset
noncomputable section

variable {T : ℕ} {ws : List ℕ} {S : Finset ℕ}

def pairTest (T i : ℕ) (F : ℕ → ℕ → ℝ) (w : List ℕ) :=
  F (edges i (T-i) w) (edges (T-i) i w)

theorem evaluate (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (hn : 0 < (validWords T ws).length)
    (hS : ∀ i ∈ S, 0 < i ∧ 2*i≤T) (F : ℕ → ℕ → ℕ → ℝ) :
    avg (validWords T ws) (fun w => ∏ i ∈ S, pairTest T i (F i) w) =
      ∏ i ∈ S, value T i (mkOrder T ws) (fun p q _ => F i p q) := by
  have hperm : ((mkOrder T ws).map Prod.fst).Perm ws := by
    simpa only [map_fst_zipIdx] using (mkOrder_perm T ws).map Prod.fst
  have hl : (validPerms T ws).length = (validWords T ws).length*multiplicityFact ws :=
    (labelled_count_eq_adjProduct T hs).trans (unlabelled_count_mul_eq_adjProduct T hs).symm
  have hv : 0 < (validPerms T ws).length := by
    rw [hl]
    exact Nat.mul_pos hn (multiplicityFact_pos _)
  rw [← avg_labels hs]
  exact factor hS _ (validOrder_mkOrder T hs) (sorted hs)
    (fun y hy => hp y.1 (hperm.mem_iff.mp (List.mem_map_of_mem hy))) hv
    (fun i p q _ => F i p q) (by intro i _ y _ _ p q z; rfl)

theorem bidirectional (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (hn : 0 < (validWords T ws).length)
    (hS : ∀ i ∈ S, 0 < i ∧ 2*i≤T) (F : ℕ → ℕ → ℕ → ℝ) :
    avg (validWords T ws) (fun w => ∏ i ∈ S, pairTest T i (F i) w) =
      ∏ i ∈ S, avg (validWords T ws) (pairTest T i (F i)) := by
  rw [evaluate hs hp hn hS]
  apply prod_congr rfl
  intro i hi
  have ht : ∀ j ∈ ({i} : Finset ℕ), 0 < j ∧ 2*j≤T := by simpa using hS i hi
  simpa using (evaluate hs hp hn ht F).symm

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.evaluate
#print axioms ComplementPairs.Stage.bidirectional
