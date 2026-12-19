import Diameter.Construction.CellCross
noncomputable section
namespace RulerGrid
open Finset Real
variable {I : Type} [DecidableEq I]

lemma cross_left (S : Finset I) (A : I → Finset ℕ) (B : Finset ℕ) (d : ℕ) :
    crossHits (S.biUnion A) B d ≤ ∑ i ∈ S, crossHits (A i) B d := by
  induction S using Finset.induction_on with
  | empty => simp [crossHits]
  | @insert i S hi ih =>
    rw [biUnion_insert,sum_insert hi]
    apply le_trans _ (add_le_add_left ih (crossHits (A i) B d))
    unfold crossHits
    rw [← sum_union_inter]
    apply le_add_of_nonneg_right
    exact sum_nonneg fun _ _ => by split <;> norm_num

omit [DecidableEq I] in
lemma cross_right (S : Finset I) (A : I → Finset ℕ) (B : Finset ℕ) (d : ℕ) :
    crossHits B (S.biUnion A) d ≤ ∑ i ∈ S, crossHits B (A i) d := by
  unfold crossHits
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  split
  next h =>
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp h
    apply le_trans _ (single_le_sum (f:=fun j => if x+d ∈ A j then (1:ℝ) else 0)
      (fun _ _ => by dsimp; split <;> norm_num) hi)
    simp [he]
  exact sum_nonneg fun _ _ => by split <;> norm_num

lemma union_lower (S : Finset I) (A : I → Finset ℕ) :
    (∑ i ∈ S, ((A i).card:ℝ)) ≤ (S.biUnion A).card +
      ∑ i ∈ S, ∑ j ∈ S, if i=j then (0:ℝ) else crossHits (A i) (A j) 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [biUnion_insert,sum_insert hi,sum_insert hi,sum_insert hi,if_pos rfl,zero_add]
    have hc : (↑(A i ∪ S.biUnion A).card:ℝ)+crossHits (A i) (S.biUnion A) 0 =
        (A i).card + ((S.biUnion A).card:ℝ) := by
      rw [cross_zero]
      exact_mod_cast card_union_add_card_inter (A i) (S.biUnion A)
    have he : (∑ j ∈ S, if i=j then (0:ℝ) else crossHits (A i) (A j) 0) =
        ∑ j ∈ S, crossHits (A i) (A j) 0 := by
      exact sum_congr rfl fun j hj => if_neg (by rintro rfl; contradiction)
    rw [he]
    have hle (j : I) :
        (∑ k ∈ S, if j=k then (0:ℝ) else crossHits (A j) (A k) 0) ≤
        ∑ k ∈ insert i S, if j=k then (0:ℝ) else crossHits (A j) (A k) 0 := by
      rw [sum_insert hi]
      apply le_add_of_nonneg_left
      rw [cross_zero]
      split <;> positivity
    linarith only [hc,ih,cross_right S A (A i) 0,sum_le_sum (s:=S) (fun j _ => hle j)]

end RulerGrid
#print axioms RulerGrid.union_lower
