import Counting.Complements.FrontRank
import Counting.Complements.FrontFold

namespace ComplementPairs.Stage
open Adjacency Finset
noncomputable section

def forecast (T c : ℕ) (ws : List ℕ) (F : ArrayTest) {h m : ℕ} (D : Fold h m) :=
  follow T c (mkOrder T ws) (fun R => F (visible T c h R))
    (restore T c (Function.invFun foldCode D))

variable {T c h : ℕ} {ws : List ℕ}

theorem fold_law (hc : h < c) (hu : 2*c ≤ T)
    (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (hn : 0 < (validWords T ws).length) (G : List ℕ → ℝ) (F : ArrayTest) :
    avg (validWords T ws) (fun w => F (tailRows T c h w) * G (early T c w)) =
    avg (validWords T ws) (fun w =>
      forecast T c ws F (foldCode (encode T c h ws.length (early T c w))) * G (early T c w)) := by
  simp_rw [visible_rows hc]
  have hd : 0 < c-h := by omega
  rw [follow_words hd (Nat.sub_le c h) hs hp hn G (fun R => F (visible T c h R))]
  apply avg_congr
  intro w hw
  have hm : (early T c w).length ≤ ws.length :=
    List.length_filter_le _ _ |>.trans_eq ((mem_validWords_iff T hs w).mp hw).1.length_eq
  have he : ∀ a ∈ early T c w, stage T a < c := by
    intro a ha
    exact of_decide_eq_true (List.mem_filter.mp ha).2
  unfold forecast
  let C := encode T c h ws.length (early T c w)
  have eq : foldCode (Function.invFun foldCode (foldCode C)) = foldCode C :=
    Function.apply_invFun_apply
  have hh : respects (fun R => F (visible T c h R)) :=
    fun _ _ h => congrArg F (visible_view h _ _ _)
  rw [follow_view hh T c (mkOrder T ws) _ _ (restore_view T c eq)]
  unfold C
  rw [restore_eq hc hu hm he,follow_restrict _ _ _ (F:=fun R => F (visible T c h R))
    (fun R => congrArg F (visible_restrict T c h R))]

theorem folded_rank {T c h : ℕ} {ws : List ℕ} (hc : h < c) (hu : 2*c ≤ T)
    (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (hn : 0 < (validWords T ws).length) {X Y : Type} [Fintype X] [Fintype Y]
    (G : X → List ℕ → ℝ) (F : Y → ArrayTest) :
    (Matrix.of fun x y => avg (validWords T ws)
      (fun w => F y (tailRows T c h w) * G x (early T c w))).rank ≤
      (ws.length+2)^(h+1) * (2*ws.length+3)^((h+1).choose 2) := by
  classical
  let P : Matrix X (Fold h ws.length) ℝ := Matrix.of fun x i =>
    avg (validWords T ws) (fun w =>
      if foldCode (encode T c h ws.length (early T c w)) = i then G x (early T c w) else 0)
  let Q : Matrix (Fold h ws.length) Y ℝ := Matrix.of fun i y => forecast T c ws (F y) i
  have eq : (Matrix.of fun x y => avg (validWords T ws)
      (fun w => F y (tailRows T c h w) * G x (early T c w))) = P * Q := by
    ext x y
    rw [Matrix.of_apply,fold_law hc hu hs hp hn,Matrix.mul_apply]
    exact avg_dot _ (fun w => foldCode (encode T c h ws.length (early T c w)))
      (fun w => G x (early T c w)) (forecast T c ws (F y))
  rw [eq,← fold_card]
  exact (Matrix.rank_mul_le_left P Q).trans P.rank_le_card_width

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.fold_law
#print axioms ComplementPairs.Stage.folded_rank
