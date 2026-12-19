import Counting.Complements.JointStep
namespace ComplementPairs
open Adjacency Finset Classical
noncomputable section

lemma branch_total {α β : Type} (L : List α) (child : α → List β)
    (F : β → ℝ) (G H : α → ℝ) (a b : ℝ)
    (hs : ∀ p ∈ L, ((child p).map F).sum = a*G p + b*H p) :
    ((L.flatMap child).map F).sum = a*(L.map G).sum+b*(L.map H).sum := by
  induction L with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,hs _ (by simp),
      ih (fun p hp => hs p (by simp [hp]))]
    simp only [List.map_cons,List.sum_cons]
    ring

lemma joint_nil (T : ℕ) (S : Finset ℕ) (k : ℕ → ℕ) :
    event T S k [] = joint T [] S k := by
  simp only [event,score,List.map_nil,pairs,joint,marginal,List.count_nil,absent]
  split
  next h =>
    symm
    exact prod_eq_one (fun i hi => if_pos (h i hi).symm)
  next h =>
    push_neg at h
    obtain ⟨i,hi,hh⟩ := h
    exact (prod_eq_zero hi (if_neg (Ne.symm hh))).symm

theorem labelled_joint {T : ℕ} {S : Finset ℕ} (hS : ∀ i ∈ S, 2*i<T)
    (ord : List Item) (hv : ValidOrder T ord) (ho : ordered T ord) (k : ℕ → ℕ) :
    ((buildValid T ord).map (event T S k)).sum =
      (buildValid T ord).length * joint T (ord.map Prod.fst) S k := by
  induction ord generalizing k with
  | nil => simp [buildValid,joint_nil]
  | cons x xs ih =>
    have ho' := (List.pairwise_cons.mp ho).2
    have he : (buildValid T (x::xs)).length = slots T x xs * (buildValid T xs).length := by
      rw [length_buildValid T hv,orderProduct,length_buildValid T hv.2,slots]
    by_cases hz : (buildValid T (x::xs)).length = 0
    · rw [List.length_eq_zero_iff.mp hz]
      simp
    have hm : 0 < slots T x xs := Nat.pos_of_ne_zero (fun h => hz (by rw [he,h,zero_mul]))
    have hl : 0 < (buildValid T xs).length :=
      Nat.pos_of_ne_zero (fun h => hz (by rw [he,h,mul_zero]))
    rw [he,Nat.cast_mul,mul_comm (slots T x xs:ℝ),mul_assoc,buildValid]
    by_cases hs : x.1 ∈ S
    · let B := ((xs.map Prod.fst).count (T-x.1):ℝ)
      rw [joint_step hv ho hS hs k hm hl]
      have h := branch_total (buildValid T xs) (validInsertions T x) (event T S k)
        (event T S k) (event T S (prev k x.1)) ((slots T x xs:ℝ)-B+k x.1)
        (if k x.1=0 then 0 else B-((k x.1-1:ℕ):ℝ))
        (fun l h => branch_sum hv ho hS hs k h)
      rw [h,ih hv.2 ho',ih hv.2 ho']
      unfold B
      ring
    · have h := branch_total (buildValid T xs) (validInsertions T x) (event T S k)
        (event T S k) (event T S k) (slots T x xs) 0 (by
          intro l hl
          obtain ⟨_,_,hr,hN⟩ := branch_data hv hl
          have hh : (validInsertions T x l).map (event T S k) =
              (validInsertions T x l).map (fun _ => event T S k l) :=
            List.map_congr_left (fun p hp => event_same hS hs hr hp k)
          rw [hh,List.map_const',List.sum_replicate,hN,nsmul_eq_mul,zero_mul,add_zero])
      rw [h,ih hv.2 ho',joint_same hv ho hS hs]
      ring

end
end ComplementPairs
#print axioms ComplementPairs.labelled_joint
