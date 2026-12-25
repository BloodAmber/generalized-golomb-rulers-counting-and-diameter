import Counting.Complements.FrontLaw

namespace ComplementPairs.Stage
open Adjacency
noncomputable section

variable {T c h : ℕ}

def through (T c : ℕ) (ord : List Item) :=
  ord.dropWhile (fun x => decide (c < stage T x.1))

def oneBatch (T c d : ℕ) (ord : List Item) (F : State → ℝ) (w : List ℕ) :=
  follow T c (through T c ord) F (state T d (early T c w))

theorem batch_labelled (hc : h < c) (ord : List Item)
    (hv : ValidOrder T ord) (ho : Sorted T ord) (hp : ∀ y ∈ ord, 0 < y.1)
    (hn : 0 < (buildValid T ord).length) (G : List ℕ → ℝ) (F : State → ℝ) :
    avg (buildValid T ord) (fun l =>
      F (state T (c-h) (early T (c+1) (l.map Prod.fst))) * G (early T c (l.map Prod.fst))) =
    avg (buildValid T ord) (fun l =>
      oneBatch T c (c-h) ord F (l.map Prod.fst) * G (early T c (l.map Prod.fst))) := by
  induction ord with
  | nil => simp [avg,buildValid,oneBatch,through,follow,early]
  | cons x xs ih =>
    by_cases hx : c < stage T x.1
    · have he : (buildValid T (x::xs)).length = slots T x xs * (buildValid T xs).length := by
        rw [length_buildValid T hv,orderProduct,length_buildValid T hv.2,slots]
      rw [he] at hn
      have hD := Nat.pos_of_mul_pos_right hn
      have hlen := fun l (h : l ∈ buildValid T xs) => (branch_data hv h).2.2.2
      have hm := ih hv.2 (List.pairwise_cons.mp ho).2
        (fun y hy => hp y (by simp [hy])) (Nat.pos_of_mul_pos_left hn)
      rw [buildValid,avg_flat hlen,avg_flat hlen]
      refine Eq.trans ?_ (hm.trans ?_)
      · apply avg_congr
        intro l hw
        apply avg_fixed (by rw [hlen l hw]; exact hD)
        intro p h
        rw [keep_early (show c+1 ≤ stage T x.1 from hx) h,keep_early hx.le h]
      · symm
        apply avg_congr
        intro l hw
        apply avg_fixed (by rw [hlen l hw]; exact hD)
        intro p h
        simp [oneBatch,through,hx,keep_early hx.le h]
    · have hm := follow_labelled (by omega : 0 < c-h) (Nat.sub_le c h) _ hv ho hp hn G F
      unfold oneBatch
      rw [show through T c (x::xs) = x::xs by simp [through,hx]]
      refine Eq.trans ?_ hm
      apply avg_congr
      intro l hl
      have ht : early T (c+1) (l.map Prod.fst) = l.map Prod.fst := by
        apply List.filter_eq_self.mpr
        intro a ha
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.mp ((mem_buildValid_sound T hl).1.mem_iff.mp hy) with rfl|hy
        · omega
        have := (List.pairwise_cons.mp ho).1 y hy
        omega
      rw [ht]

theorem batch_words {ws : List ℕ} (hc : h < c)
    (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (hn : 0 < (validWords T ws).length) (G : List ℕ → ℝ) (F : State → ℝ) :
    avg (validWords T ws) (fun w =>
      F (state T (c-h) (early T (c+1) w)) * G (early T c w)) =
    avg (validWords T ws) (fun w =>
      oneBatch T c (c-h) (mkOrder T ws) F w * G (early T c w)) := by
  have hperm : ((mkOrder T ws).map Prod.fst).Perm ws := by
    simpa only [map_fst_zipIdx] using (mkOrder_perm T ws).map Prod.fst
  have hv : 0 < (validPerms T ws).length := by
    rw [labelled_count_eq_adjProduct T hs,← unlabelled_count_mul_eq_adjProduct T hs]
    exact Nat.mul_pos hn (multiplicityFact_pos _)
  rw [← avg_labels hs,← avg_labels hs]
  exact batch_labelled hc _ (validOrder_mkOrder T hs) (sorted hs)
    (fun y hy => hp y.1 (hperm.mem_iff.mp (List.mem_map_of_mem hy))) hv G F

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.batch_words
