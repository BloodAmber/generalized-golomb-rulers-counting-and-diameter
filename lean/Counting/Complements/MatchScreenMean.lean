import Counting.Complements.MatchDominance

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

lemma population_avg (f : WordTest) :
    (𝔼 u : Population K t, f u.val) = avg (screened K t) f := by
  have nd : (screened K t).Nodup := (nodup_validWords _ _).filter _
  rw [Fintype.expect_eq_sum_div_card,avg,← List.sum_toFinset f nd,
    Finset.sum_subtype _ (fun _ => Iff.rfl) f]
  · simp only [Population,Fintype.card_coe,List.toFinset_card_of_nodup nd]
  · exact inferInstanceAs (Fintype (Population K t))

theorem population_dominance (hk : 0 < K) (ht : t ≤ K+1)
    {S : Finset ℕ} (hr : S ⊆ Icc 1 ((K+2)/2)) (f : ℕ → ℝ) (hf : Monotone f) :
    (𝔼 u : Population K t, f (subtotal (K+2) S u.val)) ≤
    avg (validWords (K+2) (gaps K t)) (fun w => f (subtotal (K+2) S w)) := by
  obtain ⟨u⟩ := inhabited_screen hk ht
  have hn : 0 < (screened K t).length :=
    List.length_pos_of_mem (List.mem_toFinset.mp u.property)
  rw [population_avg (fun w => f (subtotal (K+2) S w))]
  exact screened_dominance (sorted K t) (greedyList_pos _ _ _) _ hn hr f hf

theorem screened_hits (hk : 2 ≤ K) (ht : t ≤ K) (hi : 0 < i) (hu : 2*i ≤ K+2) :
    (𝔼 u : Population K t, (hits (K+2) i u.val : ℝ)) ≤ 2 := by
  have h := population_dominance (by omega : 0 < K) (by omega : t ≤ K+1)
    (S:={i}) (by simp; omega) (fun n => (n:ℝ)) (fun _ _ h => Nat.cast_le.mpr h)
  simp only [subtotal,sum_singleton] at h
  refine h.trans (le_trans (le_of_eq ?_) (cost_le hk ht hi hu))
  apply avg_congr
  intro w _
  simp [hits,pairTest,cost]
end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.population_dominance
#print axioms SlotMatch.Cut.screened_hits
