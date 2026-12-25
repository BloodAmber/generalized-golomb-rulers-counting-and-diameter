import Counting.Complements.BandLaw

namespace ComplementPairs.Stage
open Adjacency
noncomputable section

/-- Backward integration of just the insertion stages at or above the cut. -/
def follow (T c : ℕ) : List Item → (State → ℝ) → State → ℝ
  | [], F => F
  | x::xs, F =>
    if c ≤ stage T x.1 then follow T c xs (kernel T x.1 (slots T x xs) F)
    else F

variable {T c d : ℕ}

theorem follow_labelled (hd : 0 < d) (hc : d ≤ c) (ord : List Item)
    (hv : ValidOrder T ord) (ho : Sorted T ord) (hp : ∀ y ∈ ord, 0 < y.1)
    (hn : 0 < (buildValid T ord).length) (G : List ℕ → ℝ) (F : State → ℝ) :
    avg (buildValid T ord) (fun l => F (state T d (l.map Prod.fst)) *
      G (early T c (l.map Prod.fst))) =
    avg (buildValid T ord) (fun l =>
      follow T c ord F (state T d (early T c (l.map Prod.fst))) *
        G (early T c (l.map Prod.fst))) := by
  induction ord generalizing F with
  | nil => simp [buildValid,early,follow,avg]
  | cons x xs ih =>
    rw [follow]
    split
    next hx =>
      have he : (buildValid T (x::xs)).length = slots T x xs * (buildValid T xs).length := by
        rw [length_buildValid T hv,orderProduct,length_buildValid T hv.2,slots]
      rw [he] at hn
      have hD := Nat.pos_of_mul_pos_right hn
      have hL := Nat.pos_of_mul_pos_left hn
      have hp' : ∀ y ∈ xs, 0 < y.1 := fun y hy => hp y (by simp [hy])
      have hlen := fun l (h : l ∈ buildValid T xs) => (branch_data hv h).2.2.2
      have hm := ih hv.2 (List.pairwise_cons.mp ho).2 hp' hL (kernel T x.1 (slots T x xs) F)
      rw [buildValid,avg_flat hlen,avg_flat hlen]
      apply Eq.trans _ (Eq.trans hm _)
      · apply avg_congr
        intro l hw
        rw [← advance hd (hc.trans hx) hv hp' hw F,mul_comm,← avg_scale]
        apply avg_congr
        intro p h
        rw [keep_early hx h,mul_comm]
      · symm
        apply avg_congr
        intro l hw
        exact avg_fixed (by rw [hlen l hw]; exact hD) (fun p h => by rw [keep_early hx h])
    next hx =>
      apply avg_congr
      intro l hl
      have hs : early T c (l.map Prod.fst) = l.map Prod.fst := by
        apply List.filter_eq_self.mpr
        intro a ha
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
        have hm := (mem_buildValid_sound T hl).1
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.mp (hm.mem_iff.mp hy) with rfl|h
        · omega
        exact ((List.pairwise_cons.mp ho).1 y h).trans_lt (lt_of_not_ge hx)
      rw [hs]

theorem follow_words {ws : List ℕ} (hd : 0 < d) (hc : d ≤ c)
    (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (hn : 0 < (validWords T ws).length) (G : List ℕ → ℝ) (F : State → ℝ) :
    avg (validWords T ws) (fun w => F (state T d w) * G (early T c w)) =
    avg (validWords T ws) (fun w =>
      follow T c (mkOrder T ws) F (state T d (early T c w)) * G (early T c w)) := by
  have hperm : ((mkOrder T ws).map Prod.fst).Perm ws := by
    simpa only [map_fst_zipIdx] using (mkOrder_perm T ws).map Prod.fst
  have hv : 0 < (validPerms T ws).length := by
    rw [labelled_count_eq_adjProduct T hs,← unlabelled_count_mul_eq_adjProduct T hs]
    exact Nat.mul_pos hn (multiplicityFact_pos _)
  rw [← avg_labels hs,← avg_labels hs]
  exact follow_labelled hd hc _ (validOrder_mkOrder T hs) (sorted hs)
    (fun y hy => hp y.1 (hperm.mem_iff.mp (List.mem_map_of_mem hy))) hv G F

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.follow_words
