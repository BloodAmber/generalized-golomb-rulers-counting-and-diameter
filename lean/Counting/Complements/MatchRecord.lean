import Counting.Complements.MatchFrozen

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

variable {S : Finset ℕ}
open ComplementPairs

theorem record_eval (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (hn : 0 < (validWords T ws).length)
    (hS : ∀ i ∈ S, 0 < i ∧ 2*i≤T) (F : ℕ → Test) :
    avg (validWords T ws) (fun w => ∏ i ∈ S, record T i (F i) w) =
      ∏ i ∈ S, value T i (mkOrder T ws) (F i) := by
  have hperm : ((mkOrder T ws).map Prod.fst).Perm ws := by
    simpa only [map_fst_zipIdx] using (mkOrder_perm T ws).map Prod.fst
  have hl : (validPerms T ws).length = (validWords T ws).length*multiplicityFact ws :=
    (labelled_count_eq_adjProduct T hs).trans (unlabelled_count_mul_eq_adjProduct T hs).symm
  have hv : 0 < (validPerms T ws).length := by
    rw [hl]
    exact Nat.mul_pos hn (multiplicityFact_pos _)
  rw [← avg_labels hs]
  exact marked_factor hS _ (validOrder_mkOrder T hs) (ComplementPairs.Stage.sorted hs)
    (fun y hy => hp y.1 (hperm.mem_iff.mp (List.mem_map_of_mem hy))) hv
    F

theorem record_product (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (hn : 0 < (validWords T ws).length)
    (hS : ∀ i ∈ S, 0 < i ∧ 2*i≤T) (F : ℕ → Test) :
    avg (validWords T ws) (fun w => ∏ i ∈ S, record T i (F i) w) =
      ∏ i ∈ S, avg (validWords T ws) (record T i (F i)) := by
  rw [record_eval hs hp hn hS]
  apply prod_congr rfl
  intro i hi
  have ht : ∀ j ∈ ({i} : Finset ℕ), 0 < j ∧ 2*j≤T := by simpa using hS i hi
  simpa using (record_eval hs hp hn ht F).symm

lemma record_one (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (hn : 0 < (validWords T ws).length) (hi : 0 < i) (hu : 2*i ≤ T) (F : Test) :
    avg (validWords T ws) (record T i F) = value T i (mkOrder T ws) F := by
  simpa using record_eval hs hp hn (S:={i}) (by simpa using And.intro hi hu) (fun _ => F)

theorem record_outside (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (hn : 0 < (validWords T ws).length) (hi : 0 < i) (hu : 2*i ≤ T)
    (hr : S ⊆ Icc 1 (T/2)) (he : i ∉ S) (F : Test) (g : ℕ → ℝ) :
    avg (validWords T ws) (fun w => record T i F w * g (subtotal T S w)) =
    avg (validWords T ws) (record T i F) * avg (validWords T ws) (fun w => g (subtotal T S w)) := by
  apply lift_powers _ _ _ g
  intro z
  let H : ℕ → Test := fun j => if j=i then F else
    fun p q _ => z ^ (p + if 2*j=T then 0 else q)
  have hr' : ∀ j ∈ insert i S, 0 < j ∧ 2*j ≤ T := by
    intro j hj
    rcases mem_insert.mp hj with rfl|h
    · omega
    have := mem_Icc.mp (hr h)
    omega
  have e := record_product hs hp hn hr' H
  have e' := record_product hs hp hn (S:=S) (fun j h => hr' j (mem_insert_of_mem h)) H
  have ee (j) (hj : j ∈ S) (w : List ℕ) : record T j (H j) w = z ^ hits T j w := by
    have hj' : j ≠ i := fun eq => he (eq ▸ hj)
    rw [show H j = _ from if_neg hj']
    rfl
  simp only [prod_insert he,← e',show H i = F from if_pos rfl] at e
  simpa +contextual only [ee,subtotal,← prod_pow_eq_pow_sum] using e
end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.record_product
#print axioms SlotMatch.Cut.record_outside
