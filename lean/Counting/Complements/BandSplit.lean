import Counting.Complements.BandKernel

namespace ComplementPairs.Stage
open Adjacency
noncomputable section

lemma avg_scale {α : Type} (L : List α) (f : α → ℝ) (a : ℝ) :
    avg L (fun y => a * f y) = a * avg L f := by
  have h : (L.map fun y => a * f y).sum = a * (L.map f).sum := by
    induction L with
    | nil => simp
    | cons x l ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]
  unfold avg
  rw [h,mul_div_assoc]

def transport (T c : ℕ) : List Item → (State → ℝ) → ℝ
  | [], F => F (state T c [])
  | x::xs, F =>
    if c ≤ stage T x.1 then transport T c xs (kernel T x.1 (slots T x xs) F)
    else F (fun g _ => (slots T (T/2,0) (x::xs):ℝ)*g 0 0)

variable {T c : ℕ} {x : Item} {xs l : List Item}

lemma keep_early (hx : c ≤ stage T x.1) {p : List Item} (h : p ∈ validInsertions T x l) :
    early T c (p.map Prod.fst) = early T c (l.map Prod.fst) := by
  obtain ⟨s,t,rfl,rfl⟩ := mem_insertAll_iff.mp ((mem_validInsertions_iff _ _ _ _).mp h).1
  simp [early,List.filter_append,not_lt.mpr hx]

lemma labelled_split (hc : 0 < c) (ord : List Item) (hv : ValidOrder T ord)
    (ho : Sorted T ord) (hp : ∀ y ∈ ord, 0 < y.1) (hn : 0 < (buildValid T ord).length)
    (G : List ℕ → ℝ) (F : State → ℝ) :
    avg (buildValid T ord) (fun l => F (state T c (l.map Prod.fst)) *
      G (early T c (l.map Prod.fst))) =
    transport T c ord F * avg (buildValid T ord) (fun l => G (early T c (l.map Prod.fst))) := by
  induction ord generalizing F with
  | nil => simp [buildValid,avg,transport]
  | cons x xs ih =>
    rw [transport]
    split
    next hx =>
      have he : (buildValid T (x::xs)).length = slots T x xs * (buildValid T xs).length := by
        rw [length_buildValid T hv,orderProduct,length_buildValid T hv.2,slots]
      rw [he] at hn
      have hD := Nat.pos_of_ne_zero (fun h : slots T x xs = 0 => by simp [h] at hn)
      have hL := Nat.pos_of_ne_zero (fun h : (buildValid T xs).length = 0 => by simp [h] at hn)
      have hp' : ∀ y ∈ xs, 0 < y.1 := fun y hy => hp y (by simp [hy])
      have hlen := fun l (h : l ∈ buildValid T xs) => (branch_data hv h).2.2.2
      have hm := ih hv.2 (List.pairwise_cons.mp ho).2 hp' hL (kernel T x.1 (slots T x xs) F)
      rw [buildValid,avg_flat hlen,avg_flat hlen]
      apply Eq.trans _ (Eq.trans hm _)
      · apply avg_congr
        intro l hw
        rw [← advance hc hx hv hp' hw F,mul_comm,← avg_scale]
        apply avg_congr
        intro p h
        rw [keep_early hx h,mul_comm]
      · congr 1
        symm
        apply avg_congr
        intro l hw
        exact avg_fixed (by rw [hlen l hw]; exact hD) (fun p h => by rw [keep_early hx h])
    next hx =>
      have hs : ∀ y ∈ x::xs, stage T y.1 < c := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · omega
        · exact ((List.pairwise_cons.mp ho).1 y hy).trans_lt (lt_of_not_ge hx)
      rw [← avg_scale]
      apply avg_congr
      intro l hl
      rw [initial hc hs hv hp hl]

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.avg_scale
#print axioms ComplementPairs.Stage.keep_early
#print axioms ComplementPairs.Stage.labelled_split
