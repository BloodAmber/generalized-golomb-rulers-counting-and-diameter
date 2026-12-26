import Counting.Complements.MatchMixed

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs


def portCost (g : Fee) (R : List (ℕ × ℕ)) : ℝ :=
  ∑ x : Fin R.length, (g (R.get x).1 (R.get x).2:ℝ)

lemma project_ports {a : ℕ} {A : Word} (g : Fee) (h : Layout T (i+1) a A L ws) :
    portCost g (ports T (i+1) a A) ≤ (trail g a (early T (i+1) ws):ℝ) := by
  induction h with
  | nil => simp [ports,portCost,early,trail]
  | @gap a b A l w C hb hr hl ht ih =>
    have hL : early T (i+1) l = [] := by
      unfold early
      rw [List.filter_eq_nil_iff]
      intro x hx
      have hh := hl.1 x hx
      unfold late at hh
      simp only [decide_eq_true_eq,stage]
      omega
    have hsb : stage T b < i+1 := by unfold late at hb; unfold stage; omega
    unfold early at hL ih ⊢
    rw [List.filter_append,hL,List.nil_append,List.filter_cons_of_pos (by simpa using hsb),
      trail,ports,if_pos hr,Nat.cast_add]
    let R := ports T (i+1) b A
    have he := Fin.sum_univ_succ (n:=R.length)
      (fun x : Fin ((a,b)::R).length => (g (((a,b)::R).get x).1 (((a,b)::R).get x).2:ℝ))
    change portCost g ((a,b)::R) = _ at he
    rw [show _ = _ from he]
    exact add_le_add le_rfl ih
  | @shut a b A w C hb hr _ _ ih =>
    have hsb : stage T b < i+1 := by unfold late at hb; unfold stage; omega
    unfold early at ih ⊢
    rw [List.filter_cons_of_pos (by simpa using hsb),trail,ports,if_neg hr,Nat.cast_add]
    exact ih.trans (le_add_of_nonneg_left (by positivity))

lemma close_split (w : Population K t) :
    rowTotal (i+1) w (closeRow (K+3-(i+1))) ≤
      Flags.both (labels (i+1) w).a (labels (i+1) w).b + mixedCount i w := by
  let g := mixed (K+2-i)
  have h := project_ports g (spec (i+1) w)
  rw [early_succ_pad] at h
  have he : rowTotal (i+1) w g =
      portCost g (ports (K+2) (i+1) (K+4) (anchors (i+1) w)) :=
    Fintype.sum_equiv (finCongr (ports_length (spec (i+1) w)).symm) _ _ (fun _ => rfl)
  refine le_trans ?_ (add_le_add le_rfl (he.le.trans h))
  unfold rowTotal Flags.both
  erw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  let p := portAt (i+1) w x
  have hr : room (K+2) (i+1) p.1 p.2 :=
    (port_facts (spec (i+1) w)).1 p (List.get_mem _ _)
  unfold room at hr
  change (closeRow (K+3-(i+1)) p.1 p.2:ℝ) ≤
    (bit (decide (p.1=K+3-(i+1))):ℝ)*bit (decide (p.2=K+3-(i+1))) + g p.1 p.2
  simp only [closeRow,bit,decide_eq_true_eq,g,mixed]
  split_ifs <;> first | norm_num; done | omega

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.project_ports
#print axioms SlotMatch.Cut.close_split
