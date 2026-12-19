import Probability.Concentration.Concentration

noncomputable section
open Classical Finset
namespace RulerConcentration

lemma exp_sum_le (s : Finset ℕ) (D : ℕ) (C : ℝ) (hs : ∀ d ∈ s, D ≤ d) :
    ∑ d ∈ s, Real.exp (-(d : ℝ) + C) ≤ 2 * Real.exp (-(D : ℝ) + C) := by
  induction s using Finset.induction_on_min generalizing D with
  | h0 => simp; positivity
  | step a s ha ih =>
    have hn : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [sum_insert hn]
    have h := ih (a+1) (fun d hd => ha d hd)
    have h1 : 2 * Real.exp (-((a+1 : ℕ) : ℝ) + C) ≤ Real.exp (-(a : ℝ) + C) := by
      calc
        _ ≤ Real.exp 1 * Real.exp (-((a+1 : ℕ) : ℝ) + C) := by
          exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (by positivity)
        _ = _ := by rw [← Real.exp_add]; push_cast; ring_nf
    have had : (D : ℝ) ≤ a := by exact_mod_cast hs a (mem_insert_self _ _)
    have h2 : Real.exp (-(a : ℝ) + C) ≤ Real.exp (-(D : ℝ) + C) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith

/-- A finite sample space allows a finite set of witnesses, even when the
family of tests ranges over an unbounded set of distances. -/
theorem exp_union {Ω : Type*} [Finite Ω] (P : ℕ → Ω → Prop) (D : ℕ) (C : ℝ)
    (h : ∀ d ≥ D, (Nat.card {x // P d x} : ℝ) / Nat.card Ω ≤ Real.exp (-(d : ℝ) + C)) :
    (Nat.card {x // ∃ d ≥ D, P d x} : ℝ) / Nat.card Ω ≤ 2 * Real.exp (-(D : ℝ) + C) := by
  letI := Fintype.ofFinite Ω
  let A := {x : Ω // ∃ d ≥ D, P d x}
  choose f hf hg using (fun x : A => x.property)
  let s := univ.image f
  let T (d : ℕ) := univ.filter (P d)
  have hs (d) (hd : d ∈ s) : D ≤ d := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hd
    exact hf x
  have hc : Nat.card A ≤ ∑ d ∈ s, Nat.card {x // P d x} := by
    have hsub : (univ.filter fun x => ∃ d ≥ D, P d x) ⊆ s.biUnion T := by
      intro x hx
      let y : A := ⟨x, (mem_filter.mp hx).2⟩
      exact mem_biUnion.mpr ⟨f y, mem_image_of_mem f (mem_univ y),
        mem_filter.mpr ⟨mem_univ _, hg y⟩⟩
    simpa only [A, T, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      (card_le_card hsub).trans card_biUnion_le
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)) ?_
  rw [Nat.cast_sum, Finset.sum_div]
  exact (sum_le_sum fun d hd => h d (hs d hd)).trans (exp_sum_le s D C hs)

#print axioms exp_union
end RulerConcentration
