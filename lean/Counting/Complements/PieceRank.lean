import Counting.Complements.PieceAssembly

namespace Pieces
open Orientation Adjacency ComplementPairs.Stage Finset
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

lemma Config.rank (C : Config) (G : X → ArrayTest) (F : Y → ArrayTest) :
    (Matrix.of fun x y => avg C.words (fun w =>
      F y (tailRows C.T C.c C.h w) * G x (earlyCells C.T C.c C.h w))).rank ≤
    (C.ws.length+1)^(3*(C.h+1))*2^(2*(C.h+1)) := by
  have he : Fintype.card C.Index = (C.ws.length+1)^(3*(C.h+1)) := by
    simp only [Config.Index,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_bool,← pow_add]
    congr 1
    omega
  rw [← Matrix.rank_transpose,← he]
  simp_rw [C.expectation]
  exact join_rank C.graph (fun d y => C.rightValue (F y) d)
    (fun d x => C.leftValue (G x) d) _ C.graph_size

theorem row_rank {T c h : ℕ} {ws : List ℕ} (hc : h < c) (hu : 2*c ≤ T)
    (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (G : X → ArrayTest) (F : Y → ArrayTest) :
    (Matrix.of fun x y => avg (validWords T ws) (fun w =>
      F y (tailRows T c h w) * G x (earlyCells T c h w))).rank ≤
    (ws.length+1)^(3*(h+1))*2^(2*(h+1)) :=
  Config.rank ⟨T,c,h,ws,hc,hu,hs,hp⟩ G F

end
end Pieces
#print axioms Pieces.row_rank
