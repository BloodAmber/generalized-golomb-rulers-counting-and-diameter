import Counting.Complements.StageLaw
import Counting.Complements.StageDistance

namespace ComplementPairs.Stage
open Adjacency Finset Greedy
noncomputable section

/-- Generating function for the full representation count at the threshold. -/
theorem distance_product {T : ℕ} {ws : List ℕ} (hs : ws.Pairwise (· ≤ ·))
    (hp : ∀ y ∈ ws, 0 < y) (hn : 0 < (validWords T ws).length) (z : ℝ) :
    avg (validWords T ws) (fun w => z ^ (segSums w).count T) =
      z ^ ws.count T * ∏ i ∈ Icc 1 (T/2),
        value T i (mkOrder T ws) (fun p q _ => z ^ (p + if 2*i=T then 0 else q)) := by
  let F := fun (i p q : ℕ) => z ^ (p + if 2*i=T then 0 else q)
  have hS : ∀ i ∈ Icc 1 (T/2), 0 < i ∧ 2*i ≤ T := by
    intro i hi
    rw [mem_Icc] at hi
    omega
  rw [← evaluate hs hp hn hS F]
  let g := fun w => ∏ i ∈ Icc 1 (T/2), pairTest T i (F i) w
  have he : ∀ w ∈ validWords T ws, z ^ (segSums w).count T = z ^ ws.count T * g w := by
    intro w hw
    obtain ⟨hperm,ha⟩ := (mem_validWords_iff T hs w).mp hw
    rw [distance (fun x hx => hp x (hperm.mem_iff.mp hx)) ha,hperm.count_eq,pow_add,
      ← Finset.prod_pow_eq_pow_sum]
    rfl
  rw [avg_congr he]
  have hm (l : List (List ℕ)) : (l.map fun w => z ^ ws.count T * g w).sum =
      z ^ ws.count T * (l.map g).sum := by
    induction l with
    | nil => simp
    | cons w l ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]
  unfold avg
  rw [hm,mul_div_assoc]

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.distance_product
