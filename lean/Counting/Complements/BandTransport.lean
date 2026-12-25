import Counting.Complements.BandSplit

namespace ComplementPairs.Stage
open Adjacency
noncomputable section

variable {T c : ℕ} {ws : List ℕ}

theorem band_transport (hc : 0 < c) (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (hn : 0 < (validWords T ws).length) (G : List ℕ → ℝ) (F : State → ℝ) :
    avg (validWords T ws) (fun w => F (state T c w) * G (early T c w)) =
    transport T c (mkOrder T ws) F * avg (validWords T ws) (fun w => G (early T c w)) := by
  have hperm : ((mkOrder T ws).map Prod.fst).Perm ws := by
    simpa only [map_fst_zipIdx] using (mkOrder_perm T ws).map Prod.fst
  have hl : (validPerms T ws).length = (validWords T ws).length*multiplicityFact ws :=
    (labelled_count_eq_adjProduct T hs).trans (unlabelled_count_mul_eq_adjProduct T hs).symm
  have hv : 0 < (validPerms T ws).length := by
    rw [hl]
    exact Nat.mul_pos hn (multiplicityFact_pos _)
  rw [← avg_labels hs,← avg_labels hs]
  exact labelled_split hc _ (validOrder_mkOrder T hs) (sorted hs)
    (fun y hy => hp y.1 (hperm.mem_iff.mp (List.mem_map_of_mem hy))) hv G F

theorem band_independent (hc : 0 < c) (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (hn : 0 < (validWords T ws).length) (G : List ℕ → ℝ) (F : State → ℝ) :
    avg (validWords T ws) (fun w => F (state T c w) * G (early T c w)) =
    avg (validWords T ws) (fun w => F (state T c w)) *
      avg (validWords T ws) (fun w => G (early T c w)) := by
  have h := band_transport hc hs hp hn (fun _ => 1) F
  simp only [mul_one,avg_fixed hn (f:=fun _ => 1) (c:=1) (fun _ _ => rfl)] at h
  rw [band_transport hc hs hp hn,h]

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.band_independent
