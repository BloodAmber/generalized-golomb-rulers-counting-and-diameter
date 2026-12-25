import Counting.Complements.FrontLaw
import Mathlib.Data.Matrix.Rank

namespace ComplementPairs.Stage
open Adjacency Finset
noncomputable section

private lemma avg_dot {ι α : Type} [Fintype ι] (L : List α) (tag : α → ι)
    (u : α → ℝ) (v : ι → ℝ) [DecidableEq ι] :
    avg L (fun w => v (tag w) * u w) =
      ∑ i, avg L (fun w => if tag w = i then u w else 0) * v i := by
  unfold avg
  simp only [div_mul_eq_mul_div,← sum_div]
  congr 1
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,add_mul,sum_add_distrib,ih]
    simp [ite_mul,mul_comm]

theorem frontier_rank {T c h : ℕ} {ws : List ℕ} (hc : h < c) (hu : 2*c ≤ T)
    (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (hn : 0 < (validWords T ws).length) {X Y : Type} [Fintype X] [Fintype Y]
    (G : X → List ℕ → ℝ) (F : Y → ArrayTest) :
    (Matrix.of fun x y => avg (validWords T ws)
      (fun w => F y (tailRows T c h w) * G x (early T c w))).rank ≤
      (ws.length+2)^((h+1)^2) := by
  classical
  let P : Matrix X (Code h ws.length) ℝ := Matrix.of fun x i =>
    avg (validWords T ws) (fun w =>
      if encode T c h ws.length (early T c w) = i then G x (early T c w) else 0)
  let Q : Matrix (Code h ws.length) Y ℝ := Matrix.of fun i y => predict T c ws (F y) i
  have eq : (Matrix.of fun x y => avg (validWords T ws)
      (fun w => F y (tailRows T c h w) * G x (early T c w))) = P * Q := by
    ext x y
    rw [Matrix.of_apply,frontier_law hc hu hs hp hn,Matrix.mul_apply]
    exact avg_dot _ (fun w => encode T c h ws.length (early T c w))
      (fun w => G x (early T c w)) (predict T c ws (F y))
  rw [eq,← code_card]
  exact (Matrix.rank_mul_le_left P Q).trans P.rank_le_card_width

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.frontier_rank
