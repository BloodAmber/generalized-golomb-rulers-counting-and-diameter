import Diameter.Superlinear.FailureWitness

open Classical ExactRuler Filter RulerScaling Adjacency Greedy Finset
namespace Superlinear
noncomputable section

lemma list_union {α : Type} (L : List α) (w : α → ℝ) (s : Finset ℕ)
    (bad : α → Bool) (E : ℕ → α → Prop)
    (hw : ∀ x ∈ L, 0 ≤ w x)
    (cover : ∀ x ∈ L.filter bad, ∃ i ∈ s, E i x) :
    ((L.filter bad).map w).sum ≤
      ∑ i ∈ s, ((L.filter (fun x => decide (E i x))).map w).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx := hw x (by simp)
    have tail := ih (fun y hy => hw y (List.mem_cons_of_mem _ hy)) (by
      intro y hy
      rw [List.mem_filter] at hy
      exact cover y (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hy.1,hy.2⟩))
    have step : (if bad x then w x else 0) ≤ ∑ i ∈ s, if E i x then w x else 0 := by
      have hn (i : ℕ) (_ : i ∈ s) : 0 ≤ if E i x then w x else 0 := by split <;> simp [hx]
      split
      next h =>
        obtain ⟨i,hi,he⟩ := cover x (List.mem_filter.mpr ⟨by simp,h⟩)
        simpa [he] using single_le_sum hn hi
      · exact sum_nonneg hn
    have eq (p : α → Bool) : (((x::xs).filter p).map w).sum =
        (if p x then w x else 0) + ((xs.filter p).map w).sum := by
      cases h : p x <;> simp [List.filter,h]
    simp only [eq,decide_eq_true_eq,sum_add_distrib]
    exact add_le_add step tail

lemma path_nonneg {T : ℕ} {b : ℕ → ℝ} (r : Regular T b) (g : List ℕ)
    (hg : ∀ i ∈ g, 1 ≤ i ∧ i ≤ T-1) :
    0 ≤ WordMass.transProd T b g := by
  induction g with
  | nil => simp [WordMass.transProd]
  | cons x xs ih =>
    cases xs with
    | nil => simp [WordMass.transProd]
    | cons y ys =>
      have hx := hg x (by simp)
      rw [WordMass.transProd]
      exact mul_nonneg (transitionKernel_nonneg r.size r.nn r.pos r.strict hx.1 hx.2 y)
        (ih (by intros; apply hg; simp_all))

lemma mass_nonneg {k : ℕ} {m : ℕ → ℕ} (r : Regular (k+1) (fun i => (m i:ℝ)))
    {g : List ℕ} (hg : g.Perm (inventoryList m k)) :
    0 ≤ WordMass.stationaryMass k m g := by
  have h := path_nonneg r g (fun i hi => mem_inventoryList_le _ (hg.mem_iff.mp hi))
  cases g with
  | nil => exact le_rfl
  | cons x xs =>
    rw [WordMass.stationaryMass]
    refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) ?_) h
    unfold totalMass RulerScaling.prefixSum
    exact sum_nonneg fun i _ => Nat.cast_nonneg _

end
end Superlinear
#print axioms Superlinear.list_union
#print axioms Superlinear.mass_nonneg
