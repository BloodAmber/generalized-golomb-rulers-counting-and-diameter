import Counting.Complements.MatchProduct

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs


lemma other_caps {a b : ℕ} (hi : 2*i ≤ T) (hr : room T i a b)
    (hl : ∀ x ∈ ws, late T i x) :
    rim (rest (T+1) i) a b ws ≤ rowCap (T+1-i) a b ∧
    rim (rest (T+1) i) a b ws ≤ colCap T i ws := by
  have h : rim (rest (T+1) i) a b ws ≤ rim (hit (T+2)) a b ws := by
    cases ws with
    | nil => exact Nat.sub_le _ _
    | cons x l => exact Nat.add_le_add (Nat.sub_le _ _) (Nat.sub_le _ _)
  exact ⟨h.trans (seam_caps hi hr hl).1,h.trans (seam_caps hi hr hl).2⟩

lemma other_product {a b : ℕ} (hi : 2*i ≤ T) (hr : room T i a b)
    (hl : ∀ x ∈ ws, late T i x) :
    rim (contact (T+1) i) a b ws * rim (rest (T+1) i) a b ws ≤
      closeRow (T+1-i) a b * lowEnd i ws := by
  unfold room at hr
  have ha : a ≠ i := by omega
  have hb : b ≠ i := by omega
  cases ws with
  | nil => simp [rim,contact,ha,hb]
  | cons x l =>
    have hx := (hl x (by simp)).1
    have hy := (hl _ (List.getLast_mem (show x::l ≠ [] by simp))).1
    simp only [rim,rest,contact,hit,lowEnd,closeRow,List.head?_cons,
      List.getLast?_eq_getLast (show x::l ≠ [] by simp),Option.some.injEq,
      ha,hb,false_and,if_false,zero_add,add_zero]
    split_ifs <;> first | decide | omega

theorem other_rectangle (hi : 2*i ≤ K+2) (w : Population K t) :
    tax (lead i w) (rimMatrix (other K i) i w) ≤
      rowTotal i w (closeRow (K+3-i)) * colTotal i w (lowEnd i) / (matrix i w).n +
      (lead i w).mean * (rowTotal i w (rowCap (K+3-i)) / (matrix i w).n +
        colTotal i w (colCap (K+2) i) / (matrix i w).n) := by
  have facts := port_facts (spec i w)
  have hr (x) : room (K+2) i (portAt i w x).1 (portAt i w x).2 :=
    facts.1 _ (List.get_mem _ _)
  have hl (y : Fin (matrix i w).n) := facts.2 ((parts i w).get y) (List.get_mem _ _)
  apply tax_rectangle (lead i w) (rimMatrix (other K i) i w)
    (fun x => rowCap (K+3-i) (portAt i w x).1 (portAt i w x).2)
    (fun y => colCap (K+2) i ((parts i w).get y))
    (fun x => closeRow (K+3-i) (portAt i w x).1 (portAt i w x).2)
    (fun y => lowEnd i ((parts i w).get y))
  · exact fun x y => (other_caps hi (hr x) (hl y)).1
  · exact fun x y => (other_caps hi (hr x) (hl y)).2
  · intro x y
    exact (Nat.mul_le_mul_right _ (lead_cell hi w x y).ge).trans (other_product hi (hr x) (hl y))

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.other_product
#print axioms SlotMatch.Cut.other_rectangle
