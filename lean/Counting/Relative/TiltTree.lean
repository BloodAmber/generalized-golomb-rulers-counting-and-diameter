import Counting.Relative.RowTilt

noncomputable section
namespace RulerInterval.Relative
open Greedy Saturation Finset Real

def tree (K : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m+1 => (tree K m).biUnion fun g => (choices K g).image (fun x => x::g)

lemma mem_tree {K m : ℕ} {l : List ℕ} :
    l ∈ tree K m ↔ l.length = m ∧ (∀ x ∈ l, 2 ≤ x ∧ x ≤ K+2) ∧ AdjSumGe (K+2) l := by
  induction m generalizing l with
  | zero => cases l <;> simp [tree,AdjSumGe]
  | succ m ih =>
    cases l with
    | nil => simp [tree]
    | cons x l =>
      have he : x::l ∈ tree K (m+1) ↔ l ∈ tree K m ∧ x ∈ choices K l := by
        rw [tree,mem_biUnion]
        constructor
        · rintro ⟨g,hg,hh⟩
          obtain ⟨a,ha,e⟩ := mem_image.mp hh
          obtain ⟨rfl,rfl⟩ := List.cons.inj e
          exact ⟨hg,ha⟩
        · exact fun h => ⟨l,h.1,mem_image_of_mem _ h.2⟩
      rw [he,ih,choices,mem_Icc,max_le_iff,List.length_cons,Nat.succ.injEq,List.forall_mem_cons]
      cases l with
      | nil => simp [AdjSumGe,and_assoc]
      | cons y g =>
        simp only [List.headD_cons,AdjSumGe]
        have he : K+2-y ≤ x ↔ K+2 ≤ x+y := by omega
        rw [he]
        tauto

lemma tilted_pos (u : ℝ) (K d : ℕ) (l : List ℕ) : 0 < tilted u K d l :=
  div_pos (mul_pos (price_pos _ _) (exp_pos _)) (product_pos _ _)

theorem tree_sum (u : ℝ) (K d m : ℕ) :
    ∑ l ∈ tree K m, tilted u K d l ≤ price u (K+2) := by
  induction m with
  | zero => simp [tree,tilted,product,segSums]
  | succ m ih =>
    rw [tree,sum_biUnion]
    · apply le_trans _ ih
      apply sum_le_sum
      intro g hg
      obtain ⟨_,hp,ha⟩ := mem_tree.mp hg
      rw [sum_image (by intro x _ y _ h; exact (List.cons.inj h).1)]
      simp only [tilt_step,← sum_mul]
      unfold tilted
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right
        (tilt_row u ha (fun y hy => lt_of_lt_of_le (by decide) (hp y hy).1) d)
        (div_pos (exp_pos _) (product_pos _ _)).le
    · intro g _ h _ hne
      apply disjoint_left.mpr
      intro l hl hl'
      obtain ⟨x,_,rfl⟩ := mem_image.mp hl
      obtain ⟨y,_,e⟩ := mem_image.mp hl'
      exact hne (List.cons.inj e).2.symm

end RulerInterval.Relative
#print axioms RulerInterval.Relative.tree_sum
