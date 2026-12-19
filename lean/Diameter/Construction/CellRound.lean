import Diameter.Construction.CellStack

noncomputable section
namespace RulerGrid
open Finset Real Classical
variable {W G : ℕ} {p R : ℝ} {w : Finset ℕ → ℝ}

lemma realize_vector {X : Type} (S : Finset X) (n : X → ℕ) :
    ∃ l : List X, (∀ x ∈ l, x ∈ S) ∧
      ∀ v : X → ℝ, (l.map v).sum = ∑ x ∈ S, (n x:ℝ)*v x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨l,hl,h⟩ := ih
    refine ⟨List.replicate (n x) x ++ l,?_,?_⟩
    · intro y hy
      rcases List.mem_append.mp hy with h'|h'
      · exact mem_insert.mpr (Or.inl (List.mem_replicate.mp h').2)
      · exact mem_insert_of_mem (hl _ h')
    · intro v
      rw [List.map_append,List.sum_append,h,sum_insert hx,List.map_replicate,
        List.sum_replicate,nsmul_eq_mul]

def mass (W : ℕ) (w : Finset ℕ → ℝ) := total W w (fun P => (P.card:ℝ))
def cost (W : ℕ) (w : Finset ℕ → ℝ) := total W w (fun _ => 1)
def loss (W : ℕ) : ℝ := ∑ P ∈ patterns W, (P.card:ℝ)

lemma round_weights (hw : feasible W p 1 w) (hr : 0 ≤ R) :
    ∃ l : List (Finset ℕ), (∀ P ∈ l, P ∈ patterns W) ∧
      (l.length:ℝ) ≤ R*cost W w ∧
      R*mass W w-loss W ≤ ((l.map Finset.card).sum:ℝ) ∧
      ((l.map Finset.card).sum:ℝ) ≤ R*mass W w ∧
      ∀ k : ℕ, 0 < k → (l.map fun P => (pairs P k:ℝ)).sum ≤ R*(k:ℝ)^p := by
  obtain ⟨l,hl,he⟩ := realize_vector (patterns W) (fun P => ⌊R*w P⌋₊)
  have h (v : Finset ℕ → ℝ) (hv : ∀ P, 0 ≤ v P) :
      (l.map v).sum ≤ R*total W w v := by
    rw [he,total,mul_sum]
    apply sum_le_sum
    intro P hP
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hr (hw.1 P hP))) (hv _)
  have hc : ((l.map Finset.card).sum:ℝ) = (l.map fun P => (P.card:ℝ)).sum := by
    simp [List.map_map,Function.comp_def]
  refine ⟨l,hl,?_,?_,?_,?_⟩
  · have ht := h (fun _ => 1) (fun _ => zero_le_one)
    simpa [cost,List.map_const'] using ht
  · rw [hc,he,sub_le_iff_le_add,mass,total,mul_sum,loss,← sum_add_distrib]
    apply sum_le_sum
    intro P _
    rw [← mul_assoc]
    linarith [mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (R*w P)).le
      (Nat.cast_nonneg (α:=ℝ) P.card)]
  · rw [hc]
    exact h _ (fun _ => by positivity)
  · intro k hk
    have ht := hw.2 k hk
    rw [one_mul] at ht
    exact (h _ (fun _ => by positivity)).trans (mul_le_mul_of_nonneg_left ht hr)

theorem rounded_blocks (hw : feasible W p 1 w) (hr : 0 ≤ R)
    (hp : 0 ≤ p) (hg : 1 ≤ G) (hm : mass W w ≤ (G:ℝ)^p) :
    ∃ N : ℕ, ∃ A ⊆ range N, (N:ℝ) ≤ R*cost W w*(W+G:ℝ) ∧ spaced A 2 ∧
      R*mass W w-loss W ≤ A.card ∧
      ∀ k : ℕ, 0 < k → (pairs A k:ℝ) ≤ R*(k:ℝ)^p := by
  obtain ⟨l,hl,hc,hlow,hup,hd⟩ := round_weights hw hr
  obtain ⟨A,ha,hs,hcard,hk⟩ := stack W G hg l hl
  refine ⟨_,A,ha,?_,hs,by rw [hcard]; exact hlow,?_⟩
  · push_cast
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  intro k hpos
  by_cases h : k ≤ G
  · rw [hk k h]
    exact hd k hpos
  apply (Nat.cast_le.mpr (pairs_card A k)).trans
  rw [hcard]
  exact hup.trans (mul_le_mul_of_nonneg_left
    (hm.trans (rpow_le_rpow (by positivity) (Nat.cast_le.mpr (by omega)) hp)) hr)

end RulerGrid
#print axioms RulerGrid.rounded_blocks
