import Counting.LowerBounds.CriticalTail

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers Layers.Scale
open scoped Topology
variable {a b D p r s t : ℝ} {N K n : ℕ} {f : ℕ → ℕ} {q : ℕ → ℝ}
open MarkTilt
variable {d : ℝ} {m : ℕ → ℕ}

variable {v w : ℝ} {E : Set ℝ}
open scoped Classical

lemma right_cut (hv : 0 ≤ v) (hw : v < w) :
    ∃ y : ℝ, π^2/6 < y ∧ v < rateFn y ∧
      ∀ x : ℝ, π^2/6 ≤ x → w ≤ rateFn x → y ≤ x := by
  obtain ⟨u,hu,hu'⟩ := exists_between hw
  let z := π^2/6
  have hz : 0 < z := by unfold z; positivity
  have hp := hv.trans_lt hu
  refine ⟨(√z+√u)^2,?_,?_,?_⟩
  · change z < _
    nlinarith [Real.sq_sqrt hz.le,Real.sq_sqrt hp.le,show 0 < √z*√u by positivity]
  · change v < (√((√z+√u)^2)-√z)^2
    rw [Real.sqrt_sq (by positivity),add_sub_cancel_left,Real.sq_sqrt hp.le]
    exact hu
  intro x hx hh
  change z ≤ x at hx
  change w ≤ (√x-√z)^2 at hh
  have h := Real.sqrt_le_sqrt (hu'.le.trans hh)
  rw [Real.sqrt_sq (sub_nonneg.mpr (Real.sqrt_le_sqrt hx))] at h
  exact (pow_le_pow_left₀ (by positivity) (show √z+√u ≤ √x by linarith) 2).trans
    (Real.sq_sqrt (hz.le.trans hx)).le

lemma left_cut (hv : 0 ≤ v) (hw : v < w) (hl : v < π^2/6) :
    ∃ y : ℝ, 0 < y ∧ y < π^2/6 ∧ v < rateFn y ∧
      ∀ x : ℝ, x ≤ π^2/6 → (0 ≤ x → w ≤ rateFn x) → x ≤ y := by
  obtain ⟨u,hu,hu'⟩ := exists_between (lt_min hw hl)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hu'
  let z := π^2/6
  have hz : 0 < z := by unfold z; positivity
  have hp := hv.trans_lt hu
  have hm : 0 < √z-√u := sub_pos.mpr (Real.sqrt_lt_sqrt hp.le h2)
  refine ⟨(√z-√u)^2,by positivity,?_,?_,?_⟩
  · change _ < z
    nlinarith [Real.sq_sqrt hz.le,show 0 < √u by positivity]
  · change v < (√((√z-√u)^2)-√z)^2
    rw [Real.sqrt_sq hm.le,sub_right_comm,sub_self,zero_sub,neg_sq,Real.sq_sqrt hp.le]
    exact hu
  intro x hx hh
  rcases le_total x 0 with h|h
  · exact h.trans (sq_nonneg _)
  have ht : u ≤ (√z-√x)^2 := by
    rw [sub_sq_comm]
    exact h1.le.trans (hh h)
  have hu := Real.sqrt_le_sqrt ht
  rw [Real.sqrt_sq (sub_nonneg.mpr (Real.sqrt_le_sqrt hx))] at hu
  exact (Real.sq_sqrt h).ge.trans (pow_le_pow_left₀ (by positivity)
    (show √x ≤ √z-√u by linarith) 2)

end RulerInterval.Critical
#print axioms RulerInterval.Critical.left_cut
