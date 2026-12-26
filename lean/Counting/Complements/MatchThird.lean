import Counting.Complements.MatchHistory

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs

def third (w : Population K t) := (segSums w.val).count (K+4)

lemma no_short_triples {w : Word} (hp : ∀ x ∈ w, 2 ≤ x) (ha : AdjOk T w)
    (hc : w.count 2 ≤ 1) : triples (T+2) w = 0 := by
  match w with
  | [] | [_] | [_,_] => simp [triples]
  | a::b::c::l =>
    have h₁ := hp a (by simp)
    have h₂ := hp c (by simp)
    have h₃ := ha.1
    have h₄ := ha.2.1
    have hne : a+b+c ≠ T+2 := by
      intro e
      have ea : a=2 := by omega
      have ec : c=2 := by omega
      simp only [List.count_cons,beq_iff_eq,ea,ec,if_true] at hc
      omega
    have ht : (b::c::l).count 2 ≤ 1 := by rw [List.count_cons] at hc; omega
    rw [triples,if_neg hne,zero_add,no_short_triples (fun x hx => hp x (by simp [hx])) ha.2 ht]

lemma hit_internal (d : ℕ) (w : Word) : inside (hit d) w = doubles d w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b l =>
      rw [inside,trail,doubles]
      exact congrArg (_ + ·) ih

lemma third_edges (hk : 2 ≤ K) (w : Population K t) :
    (∀ x ∈ w.val, 2 ≤ x) ∧ third w = doubles (K+4) w.val := by
  obtain ⟨he,ha⟩ := (mem_validWords_iff _ (sorted K t) _).mp (valid w)
  have hp (x) (hx : x ∈ w.val) : 2 ≤ x := by
    have h := List.count_pos_iff.mpr (he.mem_iff.mp hx)
    rw [gaps,greedyList_count] at h
    unfold greedyCount lmCap at h
    split_ifs at h <;> omega
  have hc : w.val.count 2 ≤ 1 := by
    rw [he.count_eq,stock_count t (show 1 ≤ K by omega)]
  have hz : w.val.count (K+4) = 0 := by
    rw [he.count_eq,gaps,greedyList_count]
    unfold greedyCount
    split_ifs <;> omega
  refine ⟨hp,?_⟩
  rw [third,short_band (by omega : K+4 < 2*(K+2)) (fun x hx => by have := hp x hx; omega) ha,
    no_short_triples hp ha hc,hz,zero_add,add_zero]

theorem third_trail (hk : 2 ≤ K) (w : Population K t) :
    third w = trail (hit (K+4)) (K+4) (w.val++[K+4]) := by
  obtain ⟨hp,he⟩ := third_edges hk w
  have hr : rim (hit (K+4)) (K+4) (K+4) w.val = 0 := by
    cases hw : w.val with
    | nil => rw [rim]; unfold hit; split <;> omega
    | cons x l =>
      rw [hw] at hp
      have h₁ := hp x (by simp)
      have h₂ := hp _ (List.getLast_mem (show x::l ≠ [] by simp))
      rw [rim]; unfold hit
      split_ifs <;> omega
  rw [he,trail_gap,hr,hit_internal,trail,add_zero,add_zero]
end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.third_edges
#print axioms SlotMatch.Cut.third_trail
