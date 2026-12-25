import Counting.Complements.StageCenter

namespace ComplementPairs.Stage
open Adjacency Finset
noncomputable section

def pull (T i : ℕ) (x : Item) (xs : List Item) (F : Test) :=
  if i = stage T x.1 then
    if 2*i = T then middle ((xs.map Prod.fst).count i) (slots T x xs) F
    else step i x.1 ((xs.map Prod.fst).count (T-i)) (slots T x xs) F
  else F

def value (T i : ℕ) : List Item → Test → ℝ
  | [], F => F 0 0 0
  | x::xs, F => value T i xs (pull T i x xs F)

lemma avg_congr {α : Type} {l : List α} {f g : α → ℝ}
    (h : ∀ y ∈ l, f y = g y) : avg l f = avg l g := by
  unfold avg
  rw [List.map_congr_left h]

lemma avg_fixed {α : Type} {l : List α} (hl : 0 < l.length) {f : α → ℝ} {c : ℝ}
    (h : ∀ y ∈ l, f y = c) : avg l f = c := by
  rw [avg_congr (g:=fun _ => c) h]
  unfold avg
  rw [List.map_const',List.sum_replicate,nsmul_eq_mul,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hl).ne']

def ready (T : ℕ) (S : Finset ℕ) (ord : List Item) (F : ℕ → Test) :=
  ∀ i ∈ S, ∀ y ∈ ord, i < stage T y.1 → flat (F i)

theorem factor {T : ℕ} {S : Finset ℕ} (hS : ∀ i ∈ S, 0 < i ∧ 2*i≤T)
    (ord : List Item) (hv : ValidOrder T ord) (ho : Sorted T ord)
    (hp : ∀ y ∈ ord, 0 < y.1) (hn : 0 < (buildValid T ord).length)
    (F : ℕ → Test) (hf : ready T S ord F) :
    avg (buildValid T ord) (fun l => ∏ i ∈ S, read i (T-i) (F i) l) =
      ∏ i ∈ S, value T i ord (F i) := by
  induction ord generalizing F with
  | nil => simp [avg,buildValid,read,value,edges]
  | cons x xs ih =>
    have he : (buildValid T (x::xs)).length = slots T x xs * (buildValid T xs).length := by
      rw [length_buildValid T hv,orderProduct,length_buildValid T hv.2,slots]
    rw [he] at hn
    have hD := Nat.pos_of_ne_zero (fun h : slots T x xs = 0 => by simp [h] at hn)
    have hL := Nat.pos_of_ne_zero (fun h : (buildValid T xs).length = 0 => by simp [h] at hn)
    have hp' : ∀ y ∈ xs, 0 < y.1 := fun y hy => hp y (by simp [hy])
    let G := fun i => pull T i x xs (F i)
    have hg : ready T S xs G := by
      intro i hi y hy hlt
      have ht := (List.pairwise_cons.mp ho).1 y hy
      simp only [G,pull,if_neg (ne_of_lt (hlt.trans_le ht))]
      exact hf i hi y (by simp [hy]) hlt
    have hr := ih hv.2 (List.pairwise_cons.mp ho).2 hp' hL G hg
    simp only [value]
    apply Eq.trans _ hr
    rw [buildValid,avg_flat (n:=slots T x xs) (fun p h => (branch_data hv h).2.2.2)]
    apply avg_congr
    intro l hw
    have hc : 0 < (validInsertions T x l).length := by
      rw [(branch_data hv hw).2.2.2]; exact hD
    have hs (i : ℕ) (hi : i ∈ S) (hne : i ≠ stage T x.1) :=
      fun p (h : p ∈ validInsertions T x l) =>
        stable (hS i hi).1 (hS i hi).2 hne hv ho hp' hw (hf i hi x (by simp)) h
    rw [avg_prod hc S (stage T x.1) (fun i => read i (T-i) (F i)) (by
      intro i hi hne p h q h'
      exact (hs i hi hne p h).trans (hs i hi hne q h').symm)]
    apply prod_congr rfl
    intro i hi
    unfold G pull
    split
    next hh =>
      split
      next he =>
        rw [show T-i=i by omega]
        exact center_step (hS i hi).1 he hh.symm hv hp' hw (F i)
      next he =>
        exact local_step (hS i hi).1 (lt_of_le_of_ne (hS i hi).2 he) hh.symm hv ho hp' hw (F i)
    next hh => exact avg_fixed hc (hs i hi hh)

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.factor
