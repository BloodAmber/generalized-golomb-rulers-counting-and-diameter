import Counting.LowerBounds.GapCeiling
import Diameter.Grid.CellEnergy

noncomputable section
namespace RulerInterval.Deletion
open Finset Real Filter
open scoped Topology
variable {A B : Finset ℕ} {x d n : ℕ} {f g : ℕ → ℕ}

def starts (A : Finset ℕ) (d : ℕ) := A.filter fun x => 0 < d ∧ x+d ∈ A
def hits (A : Finset ℕ) (d : ℕ) := (starts A d).card

lemma counts (A : Finset ℕ) (d : ℕ) :
    hits A d = (Marks.differences (Marks.sorted A)).count d := by
  apply Nat.cast_injective (R:=ℝ)
  change _ = (RulerGrid.pairs A d:ℝ)
  rw [← RulerGrid.energy_count,RulerGrid.energy,hits,starts,← sum_boole]
  apply sum_congr rfl
  intro x _
  by_cases h : x+d ∈ A
  · rw [sum_eq_single_of_mem (x+d) h]
    · simp [h]
    · intro y _ hne
      split_ifs <;> first | rfl | omega
  · rw [if_neg (by simp [h])]
    symm
    apply sum_eq_zero
    intro y hy
    have : y ≠ x+d := by rintro rfl; contradiction
    split_ifs <;> first | rfl | omega

lemma starts_sub (A : Finset ℕ) (d : ℕ) : starts A d ⊆ A := filter_subset _ _

lemma starts_mono (h : A ⊆ B) (d : ℕ) : starts A d ⊆ starts B d := by
  intro x hx
  obtain ⟨hx,hd,hx'⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h hx,hd,h hx'⟩

lemma erase_hit (hx : x ∈ starts A d) : hits (A.erase x) d < hits A d := by
  apply card_lt_card
  refine ⟨starts_mono (erase_subset _ _) d,fun h => ?_⟩
  simpa using (starts_sub _ _ (h hx))

lemma outside (ha : A ⊆ range n) (hd : n ≤ d) : hits A d = 0 := by
  apply card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro x hx
  have := mem_range.mp (ha (mem_filter.mp hx).2.2)
  omega

end RulerInterval.Deletion
#print axioms RulerInterval.Deletion.counts
