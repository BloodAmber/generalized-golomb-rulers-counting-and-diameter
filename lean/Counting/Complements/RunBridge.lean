import Counting.Complements.RunBase
import Counting.Complements.RunAction

namespace ComplementPairs.Stage
open Adjacency
noncomputable section

theorem value_block {T i : ℕ} (hi : 0 < i) (hl : 2*i ≤ T)
    (xs : List Item) (hv : ValidOrder T xs) (ho : Sorted T xs)
    (hn : 0 < (buildValid T xs).length) (F : Test) :
    let w := xs.map Prod.fst
    value T i xs F = localLaw T i w F ∧ w.count i ≤ room T i w + w.count (T-i) := by
  induction xs generalizing F with
  | nil => simp [value,localLaw,blank]
  | cons x xs ih =>
    have he : (buildValid T (x::xs)).length = slots T x xs * (buildValid T xs).length := by
      rw [length_buildValid T hv,orderProduct,length_buildValid T hv.2,slots]
    rw [he] at hn
    have hd := Nat.pos_of_mul_pos_right hn
    have hn' := Nat.pos_of_mul_pos_left hn
    obtain ⟨ih1,ih2⟩ := ih hv.2 (List.pairwise_cons.mp ho).2 hn' (pull T i x xs F)
    dsimp only
    rw [value,ih1]
    by_cases hx : i = stage T x.1
    · obtain ⟨h,h0⟩ := room_eq hi hl hx.symm hv ho hd hn'
      have hr := room_same hi hx.le (xs.map Prod.fst)
      simp only [localLaw,block,pull,if_pos hx,List.map_cons,hr,List.count_cons,beq_iff_eq]
      by_cases hc : 2*i=T
      · have ha : x.1=i := by unfold stage at hx; omega
        simp only [hc,↓reduceIte,add_zero,show T-i=i by omega] at h
        simp only [hc,↓reduceIte,show T-i=i by omega,ha]
        rw [← h] at hd ⊢
        exact ⟨center_action hd F,by omega⟩
      simp only [hc,↓reduceIte] at h h0 ⊢
      by_cases ha : x.1=i
      · simp only [ha,show i ≠ T-i by omega,↓reduceIte,add_zero]
        rw [drawAll,show room T i (xs.map Prod.fst) + (xs.map Prod.fst).count (T-i) -
          (xs.map Prod.fst).count i = slots T x xs by omega]
        exact ⟨rfl,by omega⟩
      · have hb : x.1=T-i := by unfold stage at hx; omega
        specialize h0 hb
        rw [h0,add_zero] at h
        simp only [ha,hb,show T-i ≠ i by omega,↓reduceIte,add_zero,h0,drawAll]
        rw [← h] at hd ⊢
        exact ⟨high_action (by omega) hd F,by omega⟩
    · rw [outside hi hl ho hx]
      refine ⟨by simp [pull,hx],?_⟩
      have h1 : x.1 ≠ i := by unfold stage at hx; omega
      simp only [List.map_cons,List.count_cons,beq_iff_eq,h1,↓reduceIte,add_zero]
      rcases lt_or_gt_of_ne hx with ht|ht
      · rw [room_same hi ht.le]
        omega
      · have hh := earlier_counts hl (xs:=xs)
          (fun y hy => lt_of_le_of_lt ((List.pairwise_cons.mp ho).1 y hy) ht)
        omega

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.value_block
