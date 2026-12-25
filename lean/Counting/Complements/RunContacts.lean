import Mathlib.Data.Matrix.Rank
import Mathlib.Tactic

namespace RunContacts
open Matrix Finset
noncomputable section

abbrev Box (d n : ℕ) := Fin d → Fin (n+1)

variable {d n : ℕ} {W : Type}

theorem grid_rank {α : Type} [Fintype α] [DecidableEq α]
    (M : Matrix (α → Fin (n+1)) (α → Fin (n+1)) ℝ)
    (diag : ∀ i, M i i ≠ 0) (support : ∀ x y, M x y ≠ 0 → x ≤ y) :
    M.rank = (n+1)^Fintype.card α := by
  classical
  have hd : M.det ≠ 0 := by
    rw [det_apply,sum_eq_single (1 : Equiv.Perm (α → Fin (n+1)))]
    · simpa using (show (∏ i, M i i) ≠ 0 from prod_ne_zero_iff.mpr
        (fun i _ => diag i))
    · intro σ _ hn
      apply Classical.byContradiction
      intro he
      apply hn
      ext x i
      have le (y : α → Fin (n+1)) : (σ y i).val ≤ (y i).val := by
        have hm : M (σ y) y ≠ 0 := by
          intro hz
          have hz' := prod_eq_zero (mem_univ y) (f:=fun j => M (σ j) j) hz
          simp [hz'] at he
        exact support _ _ hm i
      have eq := Equiv.sum_comp σ (fun y => (y i).val)
      exact (sum_eq_sum_iff_of_le (fun y _ => le y)).mp eq x (mem_univ x)
    · simp
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hd)
  simpa [Fintype.card_fun] using rank_of_isUnit M hu

def tests (L R : W → Fin d → ℕ) (x y : Box d n) (w : W) : Prop :=
  ∀ i, L w i = 2*(x i).val ∧ R w i = 2*(n-(y i).val)

open scoped Classical in
def contact (s : Finset W) (L R : W → Fin d → ℕ) : Matrix (Box d n) (Box d n) ℝ :=
  Matrix.of fun x y => ((s.filter (tests L R x y)).card : ℝ)

theorem contact_rank (s : Finset W) (L R : W → Fin d → ℕ)
    (bound : ∀ w ∈ s, ∀ i, L w i + R w i ≤ 2*n)
    (witness : ∀ x : Box d n, ∃ w ∈ s, tests L R x x w) :
    (contact (n:=n) s L R).rank = (n+1)^d := by
  classical
  let M := contact (n:=n) s L R
  have h (x y : Box d n) : M x y ≠ 0 ↔ ∃ w ∈ s, tests L R x y w := by
    simp [M,contact,← Finset.nonempty_iff_ne_empty,Finset.Nonempty]
  have he := grid_rank M (fun i => (h i i).mpr (witness i)) (by
    intro x y he i
    obtain ⟨w,hw,hw'⟩ := (h x y).mp he
    have := bound w hw i
    obtain ⟨ha,hb⟩ := hw' i
    change (x i).val ≤ (y i).val
    omega)
  simpa using he

end
end RunContacts
#print axioms RunContacts.contact_rank
#print axioms RunContacts.grid_rank
