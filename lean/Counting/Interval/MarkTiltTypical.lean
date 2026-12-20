import Counting.Interval.MarkTiltTail

noncomputable section
namespace RulerInterval.MarkTilt
open Finset Real Soft
variable {a t : ℝ} {n x y K : ℕ}

open Greedy Filter Layers.Scale
open scoped Topology
variable {c u : ℝ}

open scoped Classical

lemma rate_pos {d : ℝ} (hd : 0 < d) (he : d ≠ π^2/6) : 0 < rateFn d := by
  apply sq_pos_of_ne_zero
  intro h
  have hh := congrArg (fun x : ℝ => x^2) (sub_eq_zero.mp h)
  dsimp only at hh
  rw [Real.sq_sqrt hd.le,Real.sq_sqrt (by positivity)] at hh
  exact he hh

def exceptional (n : ℕ) (ε : ℝ) :=
  (sets n lmCap).filter fun A => ε ≤ |deficit (layer 1 n) A - π^2/6|

theorem typical {ε : ℝ} (he : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ n : ℕ in atTop,
      ((exceptional n ε).card:ℝ) ≤
        2*(sets n lmCap).card*exp (-v*size (layer 1 n)) := by
  let z := π^2/6
  have hz : 0 < z := by unfold z; positivity
  let e := min ε (z/2)
  have hp : 0 < e := by unfold e; positivity
  have h1 : e ≤ ε := min_le_left _ _
  have h2 : e ≤ z/2 := min_le_right _ _
  have hl : 0 < z-e := by linarith
  have hu : 0 < z+e := by positivity
  have hr := rate_pos hl (show z-e ≠ z by linarith)
  have hs := rate_pos hu (show z+e ≠ z by linarith)
  obtain ⟨v,hv,hv'⟩ := exists_between (lt_min hr hs)
  refine ⟨v,hv,?_⟩
  filter_upwards [deviations hl (lt_min_iff.mp hv').1,
    deviations hu (lt_min_iff.mp hv').2] with n hlow hhigh
  let S := sets n lmCap
  let D := deficit (layer 1 n)
  let L := S.filter fun A => D A ≤ z-e
  let U := S.filter fun A => z+e ≤ D A
  have sub : exceptional n ε ⊆ L ∪ U := by
    intro A ha
    obtain ⟨hm,hh⟩ := mem_filter.mp ha
    change ε ≤ |D A - z| at hh
    rw [mem_union]
    rcases le_abs.mp hh with h|h
    · exact Or.inr (mem_filter.mpr ⟨hm,by linarith⟩)
    · exact Or.inl (mem_filter.mpr ⟨hm,by linarith⟩)
  have hlo := hlow L (filter_subset _ _) (fun A ha =>
    mul_nonneg_of_nonpos_of_nonpos (show z-e-z ≤ 0 by linarith)
      (sub_nonpos.mpr (mem_filter.mp ha).2))
  have hhi := hhigh U (filter_subset _ _) (fun A ha =>
    mul_nonneg (show 0 ≤ z+e-z by linarith) (sub_nonneg.mpr (mem_filter.mp ha).2))
  have hcard : ((exceptional n ε).card:ℝ) ≤ L.card+(U.card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  linarith only [hcard,hlo,hhi]

end RulerInterval.MarkTilt
#print axioms RulerInterval.MarkTilt.typical
