import Counting.Complements.StageLaw

namespace ComplementPairs.Stage
open Adjacency

def room (T i : ℕ) (w : List ℕ) :=
  1 + w.countP (fun a => decide (T-i < a)) - w.countP (fun a => decide (a < i))

private lemma low_le_high_add_one {T i : ℕ} (hl : 2*i ≤ T) :
    ∀ u : List ℕ, AdjOk T u →
      u.countP (fun a => decide (a < i)) ≤ u.countP (fun a => decide (T-i < a)) + 1
  | [], _ => by simp
  | [a], _ => by simp; split_ifs <;> omega
  | a :: b :: rest, ha => by
    have hab : a + b ≥ T := ha.1
    have hbr : AdjOk T (b :: rest) := ha.2
    by_cases h : a < i
    · have hrest : AdjOk T rest := by
        cases rest with
        | nil => trivial
        | cons _ _ => exact hbr.2
      have ih := low_le_high_add_one hl rest hrest
      simp only [List.countP_cons, decide_eq_true_eq] at ih ⊢
      split_ifs <;> omega
    · have ih := low_le_high_add_one hl (b :: rest) hbr
      rw [List.countP_cons (l := b :: rest), List.countP_cons (l := b :: rest)]
      simp only [decide_eq_true_eq, h, ↓reduceIte]
      split_ifs <;> omega

theorem room_eq {T i : ℕ} {x : Item} {xs : List Item}
    (hi : 0 < i) (hl : 2*i ≤ T) (hx : stage T x.1 = i)
    (hv : ValidOrder T (x::xs)) (ho : Sorted T (x::xs))
    (hs : 0 < slots T x xs) (hn : 0 < (buildValid T xs).length) :
    let w := xs.map Prod.fst
    let n := if 2*i=T then 0 else w.count i
    room T i w + w.count (T-i) = slots T x xs + n ∧ (x.1=T-i → n=0) := by
  dsimp only
  constructor
  · have hle : (xs.map Prod.fst).countP (fun a => decide (a < i)) ≤
        (xs.map Prod.fst).countP (fun a => decide (T-i < a)) + 1 := by
      obtain ⟨l, hw⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hn)
      obtain ⟨hperm, ha, _, _⟩ := branch_data hv hw
      have hpw : (l.map Prod.fst).Perm (xs.map Prod.fst) := hperm.map Prod.fst
      rw [← hpw.countP_eq, ← hpw.countP_eq]
      exact low_le_high_add_one hl (l.map Prod.fst) ha
    have hcount :
        (xs.map Prod.fst).countP (fun a => decide (a < i)) +
          (if 2*i = T then 0 else (xs.map Prod.fst).count i) +
          (xs.map Prod.fst).count (T-i) +
          (xs.map Prod.fst).countP (fun a => decide (T-i < a)) = xs.length ∧
        xs.countP (isBad T x.1) =
          (xs.map Prod.fst).countP (fun a => decide (a < i)) +
            (if 2*i = T then 0 else (xs.map Prod.fst).count i) := by
      have hr := hv.1
      have hord : ∀ y ∈ xs, stage T y.1 ≤ i := fun y hy =>
        ((List.pairwise_cons.mp ho).1 y hy).trans_eq hx
      clear hv ho hs hn hle
      induction xs with
      | nil => simp
      | cons y ys ih =>
        have h1 := hr y (by simp)
        have h2 := hord y (by simp)
        unfold stage at h2
        specialize ih (fun z hz => hr z (by simp [hz])) (fun z hz => hord z (by simp [hz]))
        simp only [List.map_cons, List.countP_cons, List.count_cons, List.length_cons,
          beq_iff_eq, isBad, decide_eq_true_eq] at ih ⊢
        by_cases he : 2*i = T <;> simp only [he, ↓reduceIte] at ih ⊢ <;> split_ifs <;> omega
    unfold room
    unfold slots at hs ⊢
    omega
  · intro hxhi
    by_cases he : 2*i = T
    · simp [he]
    · simp only [he, ↓reduceIte]
      rw [List.count_eq_zero]
      intro hm
      obtain ⟨y, hy, hyi⟩ := List.mem_map.mp hm
      have h1 := hv.1 y hy
      omega

end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.room_eq
