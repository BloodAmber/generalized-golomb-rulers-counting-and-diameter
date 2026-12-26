import Counting.Complements.MatchLocal
import Counting.Complements.BandTriple
import Counting.Complements.SteinStock

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open ComplementPairs.Stage ComplementPairs.Stage.Threshold Adjacency Greedy

def boundary (T i : ℕ) (w : List ℕ) :=
  edges i (T+1-i) w + edges (T+1-i) i w

def middle (T : ℕ) (w : List ℕ) :=
  if 2 ∣ T then 0 else edges ((T+1)/2) ((T+1)/2) w

lemma edge_split (T : ℕ) {w : List ℕ} (hp : ∀ x ∈ w, 2 ≤ x) :
    doubles (T+1) w = middle T w + ∑ i ∈ Icc 2 (T/2), boundary T i w := by
  match w with
  | [] => simp [middle,boundary,doubles,edges]
  | [_] => simp [middle,boundary,doubles,edges]
  | a::b::l =>
    have ha := hp a (by simp)
    have hb := hp b (by simp)
    let F := fun i : ℕ => (if a=i ∧ b=T+1-i then 1 else 0 : ℕ) +
      (if a=T+1-i ∧ b=i then 1 else 0)
    have he (i : ℕ) : boundary T i (a::b::l) = F i + boundary T i (b::l) := by
      simp only [boundary,F,edges]
      omega
    have hsum : ∑ i ∈ Icc 2 (T/2), F i = if a+b=T+1 ∧ a≠b then 1 else 0 := by
      split
      next h =>
        rw [sum_eq_single_of_mem (min a b) (mem_Icc.mpr (by omega))]
        · unfold F
          split_ifs <;> omega
        · intro i hi hne
          rw [mem_Icc] at hi
          unfold F
          split_ifs <;> omega
      next h =>
        apply sum_eq_zero
        intro i hi
        rw [mem_Icc] at hi
        unfold F
        split_ifs <;> omega
    rw [doubles,edge_split T (fun x hx => hp x (by simp [hx]))]
    simp only [he,sum_add_distrib,hsum,middle,edges]
    split_ifs <;> omega

lemma no_three {T : ℕ} {w : List ℕ} (hp : ∀ x ∈ w, 2 ≤ x) (ha : AdjOk T w) :
    triples (T+1) w = 0 := by
  match w with
  | [] | [_] | [_,_] => simp [triples]
  | a::b::c::l =>
    have hc := hp c (by simp)
    have hab := ha.1
    rw [triples,if_neg (by omega : a+b+c ≠ T+1),zero_add,
      no_three (fun x hx => hp x (by simp [hx])) ha.2]

theorem second_count {K t : ℕ} {w : List ℕ} (hw : w ∈ validWords (K+2) (gaps K t)) :
    (segSums w).count (K+3) = middle (K+2) w +
      ∑ i ∈ Icc 2 ((K+2)/2), boundary (K+2) i w := by
  obtain ⟨he,ha⟩ := (mem_validWords_iff _ (sorted K t) w).mp hw
  have hp (x) (hx : x ∈ w) : 2 ≤ x := by
    have h := List.count_pos_iff.mpr (he.mem_iff.mp hx)
    rw [gaps,greedyList_count] at h
    unfold greedyCount lmCap at h
    split_ifs at h <;> omega
  have hc : w.count (K+3) = 0 := by
    rw [he.count_eq,gaps,greedyList_count]
    unfold greedyCount
    split_ifs <;> omega
  change (segSums w).count (K+2+1) = _
  rw [short_band (by omega : K+2+1 < 2*(K+2)) (fun x hx => by have := hp x hx; omega) ha,
    no_three hp ha,edge_split _ hp,show w.count (K+2+1)=0 from hc,zero_add,add_zero]

end
end SlotMatch
#print axioms SlotMatch.second_count
