import Counting.Complements.FrontIterate

namespace ComplementPairs.Stage
open Adjacency Finset
noncomputable section

variable {T h : ℕ} {ws : List ℕ}

lemma avg_early_labelled (h : ℕ) (ord : List Item) (hv : ValidOrder T ord)
    (ho : Sorted T ord) (hn : 0 < (buildValid T ord).length) (G : List ℕ → ℝ) :
    avg (buildValid T ord) (fun l => G (early T (h+1) (l.map Prod.fst))) =
    avg (buildValid T (through T h ord)) (fun l => G (l.map Prod.fst)) := by
  induction ord with
  | nil => simp [avg,buildValid,through,early]
  | cons x xs ih =>
    by_cases hx : h < stage T x.1
    · have he : (buildValid T (x::xs)).length = slots T x xs * (buildValid T xs).length := by
        rw [length_buildValid T hv,orderProduct,length_buildValid T hv.2,slots]
      rw [he] at hn
      have hD := Nat.pos_of_mul_pos_right hn
      have hlen := fun l (hl : l ∈ buildValid T xs) => (branch_data hv hl).2.2.2
      rw [show through T h (x::xs) = through T h xs by simp [through,hx],
        ← ih hv.2 (List.pairwise_cons.mp ho).2 (Nat.pos_of_mul_pos_left hn),
        buildValid,avg_flat hlen]
      apply avg_congr
      intro l hl
      apply avg_fixed (by rw [hlen l hl]; exact hD)
      intro p hp
      rw [keep_early (show h+1 ≤ stage T x.1 from hx) hp]
    rw [show through T h (x::xs) = x::xs by simp [through,hx]]
    apply avg_congr
    intro l hl
    congr 1
    apply List.filter_eq_self.mpr
    intro a ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    simp only [decide_eq_true_eq]
    rcases List.mem_cons.mp ((mem_buildValid_sound T hl).1.mem_iff.mp hy) with rfl|hy
    · omega
    have := (List.pairwise_cons.mp ho).1 y hy
    omega

def seedAvg (T h : ℕ) (ws : List ℕ) (G : List ℕ → ℝ) :=
  avg (buildValid T (through T h (mkOrder T ws))) (fun l => G (l.map Prod.fst))

lemma seed_eq (hs : ws.Pairwise (· ≤ ·)) (hn : 0 < (validWords T ws).length)
    (h : ℕ) (G : List ℕ → ℝ) :
    avg (validWords T ws) (fun w => G (early T (h+1) w)) = seedAvg T h ws G := by
  have hv : 0 < (validPerms T ws).length := by
    rw [labelled_count_eq_adjProduct T hs,← unlabelled_count_mul_eq_adjProduct T hs]
    exact Nat.mul_pos hn (multiplicityFact_pos _)
  rw [← avg_labels hs]
  exact avg_early_labelled h _ (validOrder_mkOrder T hs) (sorted hs) hv G

def evaluateRows (T h : ℕ) (ws : List ℕ) (f : RowTest) :=
  seedAvg T h ws (fun w =>
    integrateRows T h ws f (T/2-h) (fun _ => 1) (encode T (h+1) h ws.length w) *
      prefixWeight T h (h+1) f w)

theorem evaluate_rows (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (hn : 0 < (validWords T ws).length) (hh : 2*h < T) (f : RowTest) :
    avg (validWords T ws) (prefixWeight T h (T/2+1) f) = evaluateRows T h ws f := by
  rw [full_rows hs hp hn hh,evaluateRows,← seed_eq hs hn]

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.evaluate_rows
