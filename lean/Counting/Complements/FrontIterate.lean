import Counting.Complements.FrontStep

namespace ComplementPairs.Stage
open Adjacency Finset
noncomputable section

abbrev RowTest := ℕ → (ℕ → ℕ) → ℝ

def prefixWeight (T h n : ℕ) (f : RowTest) (w : List ℕ) :=
  ∏ j ∈ range n, f j (bandRow T j h w)

def integrateRows (T h : ℕ) (ws : List ℕ) (f : RowTest) :
    ℕ → (Code h ws.length → ℝ) → Code h ws.length → ℝ
  | 0, V => V
  | n+1, V =>
    let c := h+1+n
    integrateRows T h ws f n (transferRow T c ws (fun r C => V C * f c r))

variable {T h : ℕ} {ws : List ℕ}

lemma prefix_frozen (f : RowTest) {w : List ℕ} (ha : AdjOk T w)
    {c : ℕ} (hc : h < c) (hu : 2*c ≤ T) :
    prefixWeight T h c f (early T c w) = prefixWeight T h c f w := by
  apply prod_congr rfl
  intro j hj
  rw [mem_range] at hj
  congr 1
  funext k
  unfold bandRow
  split
  · exact row_early (by omega) hj (by omega) ha
  rfl

lemma integrate_prefix (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (hn : 0 < (validWords T ws).length) (f : RowTest) (n : ℕ)
    (hu : h+n ≤ T/2) (V : Code h ws.length → ℝ) :
    avg (validWords T ws) (fun w =>
      V (encode T (h+1+n) h ws.length (early T (h+1+n) w)) *
      prefixWeight T h (h+1+n) f w) =
    avg (validWords T ws) (fun w =>
      integrateRows T h ws f n V (encode T (h+1) h ws.length (early T (h+1) w)) *
      prefixWeight T h (h+1) f w) := by
  induction n generalizing V with
  | zero => rfl
  | succ n ih =>
    let c := h+1+n
    have hc : h < c := by unfold c; omega
    have ht : 2*c ≤ T := by unfold c; omega
    let F := fun r C => V C * f c r
    rw [integrateRows]
    refine Eq.trans ?_ ((row_transfer hc ht hs hp hn (prefixWeight T h c f) F).trans
      (Eq.trans ?_ (ih (by omega) (transferRow T c ws F))))
    · apply avg_congr
      intro w hw
      have ha := ((mem_validWords_iff T hs w).mp hw).2
      rw [prefix_frozen f ha hc ht]
      change V (encode T (c+1) h ws.length (early T (c+1) w)) *
        prefixWeight T h (c+1) f w = _
      unfold prefixWeight F
      rw [prod_range_succ]
      ring
    apply avg_congr
    intro w hw
    rw [prefix_frozen f ((mem_validWords_iff T hs w).mp hw).2 hc ht]

theorem full_rows (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (hn : 0 < (validWords T ws).length) (hh : 2*h < T) (f : RowTest) :
    avg (validWords T ws) (prefixWeight T h (T/2+1) f) =
    avg (validWords T ws) (fun w =>
      integrateRows T h ws f (T/2-h) (fun _ => 1)
        (encode T (h+1) h ws.length (early T (h+1) w)) *
      prefixWeight T h (h+1) f (early T (h+1) w)) := by
  have hi := integrate_prefix (h:=h) hs hp hn f (T/2-h) (by omega) (fun _ => 1)
  simp only [one_mul,show h+1+(T/2-h)=T/2+1 by omega] at hi
  refine hi.trans ?_
  apply avg_congr
  intro w hw
  by_cases hu : 2*(h+1) ≤ T
  · rw [prefix_frozen f ((mem_validWords_iff T hs w).mp hw).2 (by omega) hu]
  have he : early T (h+1) w = w := by
    apply List.filter_eq_self.mpr
    intro a _
    simp only [decide_eq_true_eq,stage]
    omega
  rw [he]

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.full_rows
