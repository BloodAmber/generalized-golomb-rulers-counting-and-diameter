import Probability.Pairs.PairApprox

noncomputable section
namespace RulerInterval.Pairs
open Finset RulerMixing
variable {K : ℕ}

def outside (K : ℕ) (_g : List ℕ) (x : ℕ) : ℝ :=
  if x ∈ Icc 1 (K+1) then 0 else 1

lemma outside_bound (K : ℕ) (g : List ℕ) (x : ℕ) : |outside K g x| ≤ 1 := by
  unfold outside
  split <;> norm_num

lemma outside_cost (K : ℕ) (g : List ℕ) :
    innovation K (outside K) g =
      (g.length:ℝ) - ∑ y : Fin (K+1), (g.count (y.val+1):ℝ) := by
  induction g with
  | nil => simp [innovation]
  | cons x g ih =>
    have hf : forecastRow K (g.head?.getD K) (outside K g) = 0 := by
      apply sum_eq_zero
      intro z _
      rw [outside,if_pos (mem_Icc.mpr ⟨by omega,by omega⟩),mul_zero]
    rw [innovation,hf,ih,List.length_cons,Nat.cast_succ]
    simp only [List.count_cons,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      beq_iff_eq,sum_add_distrib]
    unfold outside
    split
    next hx =>
      obtain ⟨hx1,hx2⟩ := mem_Icc.mp hx
      let j : Fin (K+1) := ⟨x-1,by omega⟩
      have hj : x = j.val+1 := by unfold j; simp; omega
      have ht : ∑ y : Fin (K+1), (if x = y.val+1 then (1:ℝ) else 0) = 1 := by
        rw [sum_eq_single_of_mem j (mem_univ _),if_pos hj]
        intro y _ hy
        exact if_neg (fun he => hy (Fin.ext (Nat.add_right_cancel (he.symm.trans hj))))
      linarith
    next hx =>
      have ht : ∀ y : Fin (K+1), x ≠ y.val+1 := fun y he =>
        hx (mem_Icc.mpr ⟨by omega,by omega⟩)
      simp only [ht,if_false,sum_const_zero]
      ring

lemma unused_le (K : ℕ) (f : ℕ → ℕ) (g : List ℕ) :
    unused K f g ≤ (∑ y : Fin (K+1), (f (y.val+1):ℝ)) -
      g.length + 1 + innovation K (outside K) g := by
  rw [unused,sum_sub_distrib]
  unfold visits
  have h := outside_cost K g.tail
  cases g with
  | nil => simp [innovation]
  | cons x g =>
    rw [List.tail_cons] at h
    have hf : forecastRow K (g.head?.getD K) (outside K g) = 0 := by
      apply sum_eq_zero
      intro z _
      rw [outside,if_pos (mem_Icc.mpr ⟨by omega,by omega⟩),mul_zero]
    rw [List.tail_cons,List.length_cons,Nat.cast_succ,innovation,hf,h]
    unfold outside
    split <;> linarith

end RulerInterval.Pairs
#print axioms RulerInterval.Pairs.unused_le
