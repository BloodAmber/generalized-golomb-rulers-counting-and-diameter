import Counting.Complements.FrontSym

namespace ComplementPairs.Stage
open Finset
noncomputable section

def hit (T j k : ℕ) : Cost := fun a b =>
  if a+b=T+k ∧ rowIndex T a b=j then 1 else 0

lemma symmetric_hit (T j k a b : ℕ) : hit T j k a b = hit T j k b a := by
  simp [hit,rowIndex,min_comm,add_comm]

lemma edge_sum {ι : Type} (s : Finset ι) (f : ι → Cost) (T d : ℕ) (w : List ℕ) :
    state T d w (fun _ _ => 0) (fun a b => ∑ i ∈ s, f i a b) =
      ∑ i ∈ s, state T d w (fun _ _ => 0) (f i) := by
  unfold state
  generalize (0 : ℕ) = z
  induction w generalizing z with
  | nil =>
    simp only [walk,toll,ite_self,zero_add]
    split <;> simp
  | cons a l ih =>
    simp only [walk,ih,sum_add_distrib]
    congr 1
    simp only [toll,ite_self,zero_add]
    split <;> simp

def visible (T c h : ℕ) (R : State) (j k : ℕ) :=
  if c ≤ j ∧ k ≤ h then ⌊R (fun _ _ => 0) (hit T j k)⌋₊ else 0

lemma visible_view {R S : State} (hr : sameView R S) (T c h : ℕ) :
    visible T c h R = visible T c h S := by
  funext j k
  simp only [visible,hr (fun _ _ => 0) _ (fun _ _ => rfl) (symmetric_hit T j k)]

lemma visible_restrict (T c h : ℕ) (R : State) :
    visible T c h (restrictEdges c R) = visible T c h R := by
  funext j k
  unfold visible
  split
  next hj =>
    have he : (fun a b => if c ≤ a ∧ c ≤ b then hit T j k a b else 0) = hit T j k := by
      funext a b
      unfold hit rowIndex
      split_ifs <;> first | rfl | exfalso; omega
    simp only [restrictEdges,he]
  rfl

lemma visible_rows {T c h : ℕ} (hc : h < c) (w : List ℕ) :
    tailRows T c h w = visible T c h (state T (c-h) w) := by
  funext j k
  unfold tailRows visible
  split
  next hj =>
    let f : ℕ → Cost := fun i => if rowIndex T i (T+k-i) = j then
      atom i (T+k-i) else fun _ _ => 0
    have he : hit T j k = fun a b => ∑ i ∈ Ico 1 (T+k), f i a b := by
      funext a b
      rw [sum_eq_single a]
      · by_cases he : b = T+k-a
        · subst b
          by_cases hle : a ≤ T+k
          · simp [hit,f,atom,ite_apply,Nat.add_sub_of_le hle]
          · simp [hit,f,atom,ite_apply,Nat.sub_eq_zero_of_le (le_of_not_ge hle),
              rowIndex,show 0 ≠ j by omega]
        · have hne : a+b ≠ T+k := by omega
          simp [hit,f,atom,ite_apply,hne,he]
      · intro i _ hn
        simp [f,atom,hn.symm,ite_apply]
      · intro hn
        rw [mem_Ico] at hn
        unfold f atom rowIndex
        split_ifs <;> first | rfl | exfalso; omega
    rw [he,edge_sum,row,if_neg (by omega : j ≠ k),zero_add]
    have eq : (∑ a ∈ Ico 1 (T+k), state T (c-h) w (fun _ _ => 0) (f a)) =
        ((∑ a ∈ Ico 1 (T+k), if rowIndex T a (T+k-a) = j then edges a (T+k-a) w else 0 : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      apply sum_congr rfl
      intro a ha
      unfold f
      split
      next hh =>
        unfold rowIndex at hh
        exact state_edges (by omega) (by unfold stage; omega) (by unfold stage; omega) w
      · have hzero (z : ℕ) : walk (toll T (c-h) (fun _ _ => 0) (fun _ _ => 0)) z w = 0 := by
          induction w generalizing z <;> simp [walk,toll, *]
        simp [state,hzero]
    rw [eq,Nat.floor_natCast]
  rfl

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.visible_rows
