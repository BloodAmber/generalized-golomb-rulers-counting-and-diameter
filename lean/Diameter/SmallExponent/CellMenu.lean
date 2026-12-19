import Diameter.SmallExponent.CellHarmonic
noncomputable section
namespace RulerGrid
open Real Finset Classical
variable {K W m N : ℕ}

def Menu (K W m : ℕ) (w : Finset ℕ → ℝ) :=
  (∀ P ∈ patterns W, 0 ≤ w P) ∧ cost W w = 1 ∧
  (1-3/(K:ℝ))*((W:ℝ)/K) ≤ mass W w ∧
  ∀ d : ℕ, 0 < d → row W w d ≤ (W:ℝ)/(K:ℝ)^2*(1-deficit m ((d:ℝ)/K))

theorem menu_entry (hm : 0 < m) (hk : 0 < K) (hn : 0 < N) (he : W=N*(m*K)) :
    ∃ w, Menu K W m w := by
  subst W
  have hh := Nat.mul_pos hm hk
  haveI : NeZero (m*K) := ⟨hh.ne'⟩
  have ht : 2 ≤ (2:ℕ) := le_rfl
  refine ⟨manyWeights N (m*K) m 2,?_,?_,?_,?_⟩
  · intro P _
    unfold manyWeights avg
    positivity
  · rw [cost,many_total N (m*K) m ht,avg_const]
  · rw [mass,many_total N (m*K) m ht]
    apply le_trans _ (sparse_mass hh hn m 2 (a:=3/(2*(↑(m*K:ℕ):ℝ))) (by
      push_cast
      rw [← mul_assoc,← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      nlinarith))
    apply le_of_eq
    push_cast
    field_simp
    <;> ring
  intro d hd
  rw [row,many_total N (m*K) m ht]
  apply (avg_le _ _ (fun σ : Layers N (m*K) m =>
    Nat.cast_le (α:=ℝ) |>.mpr (pairs_mono (thin_sub (layers σ) 2) d))).trans
  apply (union_pairs hh hn m hd).trans_eq
  unfold deficit
  push_cast
  rw [div_div,mul_comm (K:ℝ) (m:ℝ)]
  field_simp
  <;> ring

theorem menu_all (hk : 0 < K) (hn : 0 < N) {m : ℕ} (hm : 0 < m) (hmk : m ≤ K) :
    ∃ w, Menu K (N*K.factorial*K) m w := by
  obtain ⟨j,hj⟩ := Nat.dvd_factorial hm hmk
  have hpos := Nat.factorial_pos K
  rw [hj] at hpos
  exact menu_entry hm hk (Nat.mul_pos hn (Nat.pos_of_mul_pos_left hpos))
    (by rw [hj]; ring)

end RulerGrid
#print axioms RulerGrid.menu_all
