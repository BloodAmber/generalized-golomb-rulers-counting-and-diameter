import Counting.Complements.InventoryJoint
namespace ComplementPairs
open Adjacency Finset Classical
noncomputable section

lemma supply {T i : ℕ} (_hi : 2*i<T) {g : List ℕ} (hg : AdjOk T g) :
    g.countP (fun x => decide (x ≤ i)) +
      (if ∃ a l, g=a::l ∧ T ≤ a+i then 1 else 0) ≤
    1+compatCount T g i := by
  classical
  induction g with
  | nil => simp [compatCount]
  | cons a l ih =>
    have hl : AdjOk T l := by cases l with | nil => trivial | cons => exact hg.2
    specialize ih hl
    have he : a ≤ i → ∃ b r, l=b::r ∧ T ≤ b+i ∨ l=[] := by
      intro ha
      cases l with
      | nil => exact ⟨0,[],Or.inr rfl⟩
      | cons b r =>
        have := hg.1
        exact ⟨b,r,Or.inl ⟨rfl,by omega⟩⟩
    simp only [compatCount,List.countP_cons,decide_eq_true_eq] at ih ⊢
    simp only [List.cons.injEq,exists_and_right,exists_eq_left',exists_eq_left]
    by_cases ha : a ≤ i
    · obtain ⟨b,r,h⟩ := he ha
      rcases h with h|h
      · rw [if_pos (show ∃ a l', l=a::l' ∧ T ≤ a+i from ⟨b,r,h⟩)] at ih
        split_ifs <;> omega
      · subst l; simp; split_ifs; omega
    · split_ifs at * <;> omega

lemma count_break (i : ℕ) (g : List ℕ) :
    g.countP (fun x => decide (x ≤ i)) =
      g.countP (fun x => decide (x < i)) + g.count i := by
  induction g with
  | nil => simp
  | cons a g ih =>
    simp only [List.countP_cons,List.count_cons,decide_eq_true_eq,beq_iff_eq]
    split_ifs <;> omega

lemma compat_break {T i : ℕ} (hi : 1 ≤ i) (ht : i < T) (g : List ℕ) :
    compatCount T g i = compatCount T g (i-1) + g.count (T-i) := by
  induction g with
  | nil => simp [compatCount]
  | cons a g ih =>
    simp only [compatCount,List.countP_cons,List.count_cons,decide_eq_true_eq,beq_iff_eq] at ih ⊢
    split_ifs <;> omega

lemma feasible_pool {T i : ℕ} (hi : 1 ≤ i) (ht : 2*i<T) {g : List ℕ} (hg : AdjOk T g) :
    max (g.count i) (g.count (T-i)) ≤ pool T g i := by
  have h := supply ht hg
  have h' := supply (by omega : 2*(i-1)<T) hg
  have he : g.countP (fun x => decide (x ≤ i-1)) = g.countP (fun x => decide (x < i)) := by
    congr 1
    funext x
    simp only [decide_eq_decide]
    omega
  rw [count_break] at h
  rw [he] at h'
  have hh := compat_break hi (by omega : i<T) g
  unfold pool
  omega

theorem population_bounds (K : ℕ) (b : ℕ → ℕ) {i : ℕ} (hi : 1 ≤ i) (ht : 2*i<K+1)
    (hn : 0 < (validWords (K+1) (inventoryList b K)).length) :
    max (b i) (b (K+1-i)) ≤ population K b i := by
  obtain ⟨g,hg⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hn)
  obtain ⟨hp,ha⟩ := (mem_validWords_iff _ (inventoryList_sorted b K) _).mp hg
  have h := feasible_pool hi ht ha
  have he : pool (K+1) g i = pool (K+1) (inventoryList b K) i := by
    simp only [pool,compatCount,hp.countP_eq]
  rw [he,population_eq (mem_Icc.mpr (by omega)),hp.count_eq,hp.count_eq,
    inventoryList_count,inventoryList_count,if_pos (by omega),if_pos (by omega)] at h
  exact h

end
end ComplementPairs
#print axioms ComplementPairs.population_bounds
