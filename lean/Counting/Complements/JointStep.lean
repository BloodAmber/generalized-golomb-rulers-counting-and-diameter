import Counting.Complements.PairBranch
namespace ComplementPairs
open Adjacency Finset Classical
noncomputable section

def joint (T : ℕ) (w : List ℕ) (S : Finset ℕ) (k : ℕ → ℕ) :=
  ∏ i ∈ S, marginal T w i (k i)

variable {T : ℕ} {x : Item} {xs : List Item} {S : Finset ℕ}

lemma joint_same (hv : ValidOrder T (x::xs)) (ho : ordered T (x::xs))
    (hS : ∀ i ∈ S, 2*i<T) (hs : x.1 ∉ S) (k : ℕ → ℕ) :
    joint T ((x::xs).map Prod.fst) S k = joint T (xs.map Prod.fst) S k :=
  prod_congr rfl fun i hi => marginal_same hv ho (hS i hi) (by rintro rfl;contradiction) _

lemma joint_step (hv : ValidOrder T (x::xs)) (ho : ordered T (x::xs))
    (hS : ∀ i ∈ S, 2*i<T) (hs : x.1 ∈ S) (k : ℕ → ℕ)
    (hm : 0 < slots T x xs) (hl : (buildValid T xs).length > 0) :
    let m : ℝ := slots T x xs
    let w := xs.map Prod.fst
    let b : ℝ := w.count (T-x.1)
    m*joint T ((x::xs).map Prod.fst) S k =
      (m-b+k x.1)*joint T w S k +
      (if k x.1 = 0 then 0 else b-((k x.1-1:ℕ):ℝ))*joint T w S (prev k x.1) := by
  intro m w b
  have hx := hS _ hs
  have he : pool T w x.1 = slots T x xs + w.count x.1 := pool_eq hv ho hx hm
  have hb : w.count (T-x.1) ≤ pool T w x.1 := by
    obtain ⟨l,h⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hl)
    obtain ⟨hp,_,_,hN⟩ := branch_data hv h
    rw [he,← hN]
    unfold w
    rw [← branch_hits hv ho hx h]
    apply Nat.add_le_add List.countP_le_length
    exact (score_le T x.1 l).trans_eq ((hp.map Prod.fst).count_eq _)
  have hn : w.count x.1 < pool T w x.1 := by omega
  have hd := draw_step hb hn (k x.1)
  have hr : (pool T w x.1:ℝ)-(w.count x.1:ℝ) = m := by
    rw [he,Nat.cast_add,add_sub_cancel_right]
  rw [hr] at hd
  have ht : joint T ((x::xs).map Prod.fst) (S.erase x.1) k =
      joint T w (S.erase x.1) k :=
    joint_same hv ho (fun i hi => hS i (mem_of_mem_erase hi)) (by simp) k
  have hd' : joint T w (S.erase x.1) (prev k x.1) = joint T w (S.erase x.1) k := by
    refine prod_congr rfl fun i hi => ?_
    rw [prev,if_neg (mem_erase.mp hi).1]
  have hsplit (y : List ℕ) (a : ℕ → ℕ) :
      joint T y S a = marginal T y x.1 (a x.1) * joint T y (S.erase x.1) a :=
    (mul_prod_erase _ _ hs).symm
  rw [hsplit,hsplit w k,hsplit w (prev k x.1),ht,hd',marginal_step hx,
    show prev k x.1 x.1 = k x.1-1 by simp [prev]]
  change m * (draw (pool T w x.1) _ _ _ * _) = _
  rw [← mul_assoc,hd,add_mul]
  unfold marginal b w
  split <;> ring

end
end ComplementPairs
#print axioms ComplementPairs.joint_step
