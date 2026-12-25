import Counting.Complements.RunBridge
import Counting.Complements.StageGenerating

namespace ComplementPairs.Stage
open Adjacency Finset Greedy
noncomputable section

def runPGF (T i : ℕ) (w : List ℕ) (u v : ℝ) :=
  let R := room T i w
  let B := w.count (T-i)
  let n := w.count i
  if 2*i=T then highMean R B (fun r => u^(B-r))
  else highMean R B (fun r =>
    slotCoeff u v (R-r) r r (B-r) n / (R+B).choose n)

theorem run_value {T i : ℕ} {ws : List ℕ} (hs : ws.Pairwise (· ≤ ·))
    (hn : 0 < (validWords T ws).length) (hi : 0 < i) (hl : 2*i ≤ T) (u v : ℝ) :
    value T i (mkOrder T ws) (fun p q _ => u^p*v^(if 2*i=T then 0 else q)) =
      runPGF T i ws u v := by
  have hp : ((mkOrder T ws).map Prod.fst).Perm ws := by
    simpa only [map_fst_zipIdx] using (mkOrder_perm T ws).map Prod.fst
  have hv : 0 < (validPerms T ws).length := by
    rw [labelled_count_eq_adjProduct T hs,← unlabelled_count_mul_eq_adjProduct T hs]
    exact Nat.mul_pos hn (multiplicityFact_pos _)
  obtain ⟨h,hb⟩ := value_block hi hl _ (validOrder_mkOrder T hs) (sorted hs) hv
    (fun p q _ => u^p*v^(if 2*i=T then 0 else q))
  rw [h]
  simp only [localLaw,block,runPGF,room,hp.count_eq,hp.countP_eq] at hb ⊢
  by_cases he : 2*i=T
  · simp [he]
  simp only [he,↓reduceIte]
  apply high_congr
  intro r hr hr'
  simpa using draw_coeff i (ws.count (T-i)) u v (ws.count i)
    (p:=0) (q:=0) (a:=room T i ws-r) (b:=r) (c:=r) (d:=ws.count (T-i)-r)
    hb (by omega) (by omega) (by unfold room; omega)

theorem distance_runs {T : ℕ} {ws : List ℕ} (hs : ws.Pairwise (· ≤ ·))
    (hp : ∀ y ∈ ws, 0 < y) (hn : 0 < (validWords T ws).length) (z : ℝ) :
    avg (validWords T ws) (fun w => z ^ (segSums w).count T) =
      z ^ ws.count T * ∏ i ∈ Icc 1 (T/2), runPGF T i ws z z := by
  rw [distance_product hs hp hn]
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [mem_Icc] at hi
  simp only [pow_add]
  exact run_value hs hn hi.1 (by omega) z z

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.run_value
#print axioms ComplementPairs.Stage.distance_runs
