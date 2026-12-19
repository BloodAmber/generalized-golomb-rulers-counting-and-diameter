import Counting.Complements.PairSlots
import Counting.Complements.DrawStep
import Diameter.Rejection.LowOrder
namespace ComplementPairs
open Adjacency
noncomputable section

def pool (T : ℕ) (w : List ℕ) (i : ℕ) :=
  1 + compatCount T w i - w.countP (fun j => decide (j < i))

def marginal (T : ℕ) (w : List ℕ) (i k : ℕ) :=
  draw (pool T w i) (w.count (T-i)) (w.count i) k

def slots (T : ℕ) (x : Item) (xs : List Item) :=
  xs.length+1-2*xs.countP (isBad T x.1)

abbrev ordered (T : ℕ) (ord : List Item) :=
  ord.Pairwise (fun x y => 2*x.1 < T → 2*y.1 < T → y.1 ≤ x.1)

variable {T : ℕ} {x : Item} {xs : List Item}

lemma score_le (T i : ℕ) (l : List Item) :
    score T i l ≤ (l.map Prod.fst).count i := by
  unfold score
  induction l with
  | nil => simp [pairs]
  | cons a l ih =>
    cases l with
    | nil => simp [pairs]
    | cons b l =>
      simp only [List.map_cons,pairs,List.count_cons,beq_iff_eq] at ih ⊢
      by_cases h : b.1 = i <;> simp only [h,↓reduceIte] at * <;> split_ifs <;> omega

lemma absent (D B k : ℕ) : draw D B 0 k = if k=0 then 1 else 0 := by
  cases k <;> simp [draw,ways]

lemma marginal_same (hv : ValidOrder T (x::xs)) (ho : ordered T (x::xs))
    {i : ℕ} (hi : 2*i<T) (hne : x.1 ≠ i) (k : ℕ) :
    marginal T ((x::xs).map Prod.fst) i k = marginal T (xs.map Prod.fst) i k := by
  by_cases hm : i ∈ xs.map Prod.fst
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
    have he := hv.1 y hy
    have h1 : x.1+y.1<T := by omega
    have h2 : ¬ x.1 < y.1 := by
      have hh := (List.pairwise_cons.mp ho).1 y hy
      omega
    simp [marginal,pool,compatCount,List.count_cons,List.countP_cons,hne,
      show x.1 ≠ T-y.1 by omega,h2,show ¬ x.1+y.1 ≥ T by omega]
  · simp [marginal,List.count_cons,hne,List.count_eq_zero_of_not_mem hm,absent]

lemma pool_eq (hv : ValidOrder T (x::xs)) (ho : ordered T (x::xs))
    (hx : 2*x.1<T) (hs : 0 < slots T x xs) :
    pool T (xs.map Prod.fst) x.1 = slots T x xs + (xs.map Prod.fst).count x.1 := by
  have h : compatCount T (xs.map Prod.fst) x.1 + xs.countP (isBad T x.1) = xs.length ∧
      (xs.map Prod.fst).countP (fun j => decide (j < x.1)) + (xs.map Prod.fst).count x.1 =
      xs.countP (isBad T x.1) := by
    have hr := hv.1
    have hl := (List.pairwise_cons.mp ho).1
    clear hv ho hs
    induction xs with
    | nil => simp [compatCount]
    | cons y ys ih =>
      have h1 := hr y (by simp)
      have h2 := hl y (by simp) hx
      specialize ih (fun z hz => hr z (by simp [hz])) (fun z hz => hl z (by simp [hz]))
      simp only [compatCount,List.map_cons,List.count_cons,List.countP_cons,List.length_cons,
        beq_iff_eq,isBad,decide_eq_true_eq] at ih ⊢
      split_ifs <;> omega
  unfold pool
  unfold slots at *
  omega

lemma marginal_step (hx : 2*x.1<T) (k : ℕ) :
    marginal T ((x::xs).map Prod.fst) x.1 k =
      draw (pool T (xs.map Prod.fst) x.1) ((xs.map Prod.fst).count (T-x.1))
        ((xs.map Prod.fst).count x.1+1) k := by
  simp [marginal,pool,compatCount,List.count_cons,List.countP_cons,
    show x.1 ≠ T-x.1 by omega,show ¬ x.1+x.1 ≥ T by omega]

end
end ComplementPairs
#print axioms ComplementPairs.pool_eq
#print axioms ComplementPairs.marginal_same
