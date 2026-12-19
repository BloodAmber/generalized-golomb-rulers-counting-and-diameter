import Probability.Pairs.PairDeficit

noncomputable section
namespace RulerInterval.Pairs
open Real Filter Finset Topology RulerMixing RulerWindowTV Rounding
variable {K : ℕ}

def shortage (t : ℝ) (j : ℕ) := max (1 - (j:ℝ)/t) 0

lemma discrete_pair (y z : Fin (K+1)) :
    discrete K 2 ![y,z] =
      if refAllowed K y z then 1/(refTotalDeg K:ℝ) else 0 := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (refDeg_pos K y)
  have hz := Nat.cast_pos (α:=ℝ) |>.mpr (refTotalDeg_pos K)
  change refStationary K y * (refTrans K y z * 1) = _
  rw [refStationary,refTrans]
  split
  · field_simp
    all_goals ring
  · ring

lemma discrete_overlap (K : ℕ) (g : List ℕ) (hl : 0 < g.length-1) :
    deficit (discrete K 2) g = observed K
      (shortage (((g.length-1:ℕ):ℝ)/(refTotalDeg K:ℝ))) g / (refTotalDeg K:ℝ) := by
  have hz := Nat.cast_pos (α:=ℝ) |>.mpr (refTotalDeg_pos K)
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr hl
  rw [deficit,split_pairs,observed,sum_div]
  apply sum_congr rfl
  intro y _
  rw [sum_div,refNeighbors,sum_filter]
  apply sum_congr rfl
  intro z _
  rw [discrete_pair]
  change max (_ - ((hits y g z:ℝ) / ((g.length-1:ℕ):ℝ))) 0 = _
  split
  · unfold shortage
    have hh : (1-(hits y g z:ℝ)/(((g.length-1:ℕ):ℝ)/(refTotalDeg K:ℝ))) /
        (refTotalDeg K:ℝ) = 1/(refTotalDeg K:ℝ)-(hits y g z:ℝ)/((g.length-1:ℕ):ℝ) := by
      field_simp
      ring
    rw [← max_div_div_right hz.le,zero_div,hh]
  · exact max_eq_right (sub_nonpos.mpr (by positivity))

lemma hist_integral (K : ℕ) (g : List ℕ) {u : ℕ → ℝ} {L : ℕ}
    (hu : ∀ j, L ≤ j → u j = 0) :
    observed K u g / (refTotalDeg K:ℝ) =
      ∑ j ∈ range L, histogram K g j * u j := by
  simp only [histogram,observed,div_mul_eq_mul_div,← sum_div,sum_mul]
  congr 1
  rw [sum_comm (s:=range L)]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  by_cases h : hits y g z < L
  · rw [sum_eq_single_of_mem (hits y g z) (mem_range.mpr h)]
    · simp [atom]
    intro j _ hj
    simp [atom,Ne.symm hj]
  · rw [hu _ (le_of_not_gt h)]
    symm
    apply sum_eq_zero
    intro j hj
    have := mem_range.mp hj
    simp [atom,show hits y g z ≠ j by omega]

lemma overlap_formula (K : ℕ) (g : List ℕ) (L : ℕ)
    (ht : 0 < ((g.length-1:ℕ):ℝ)/(refTotalDeg K:ℝ))
    (hl : ((g.length-1:ℕ):ℝ)/(refTotalDeg K:ℝ) ≤ L) :
    deficit (discrete K 2) g =
      ∑ j ∈ range L, histogram K g j *
        shortage (((g.length-1:ℕ):ℝ)/(refTotalDeg K:ℝ)) j := by
  have hz := Nat.cast_pos (α:=ℝ) |>.mpr (refTotalDeg_pos K)
  have hp : 0 < g.length-1 := Nat.cast_pos (α:=ℝ) |>.mp
    (by rw [lt_div_iff₀ hz,zero_mul] at ht; exact ht)
  rw [discrete_overlap K g hp]
  apply hist_integral
  intro j hj
  exact max_eq_right (sub_nonpos.mpr ((one_le_div ht).mpr (hl.trans (Nat.cast_le.mpr hj))))

end RulerInterval.Pairs
#print axioms RulerInterval.Pairs.overlap_formula
