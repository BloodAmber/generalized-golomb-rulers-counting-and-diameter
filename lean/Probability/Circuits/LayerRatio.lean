import Probability.Circuits.LayerDet
import Probability.Circuits.LayerRows

noncomputable section
open Classical Matrix Finset TourFiber LastExit LMGraph FullLayer
namespace PartialTrees
variable {K t : ℕ}

def gain (K t : ℕ) : ℝ :=
  let l := K+1-t
  if t < l then ((l : ℝ)+1) / ((l : ℝ)*((t:ℝ)-1))
  else if t = l then 2/((t:ℝ)-1)
  else ((l:ℝ)-1)/((l:ℝ)*(t:ℝ)+1)

theorem step (ht : 2 ≤ t) (hk : t ≤ K) (hp : 0 < (M K (t-1)).det) :
    (M K t).det = (M K (t-1)).det * (1 + gain K t) := by
  let i : Fin K := ⟨t-1,by omega⟩
  let j : Fin K := ⟨K-t,by omega⟩
  obtain ⟨x,hx,e⟩ := add_column _ i j hp.ne'
  have h : x j = gain K t := LayerRows.layer_row_entry ht hk hx
  rw [h] at e
  rw [step_matrix ht hk]
  exact e

theorem gain_nonneg (ht : 2 ≤ t) (hk : t ≤ K) : 0 ≤ gain K t := by
  have a : 0 < (t:ℝ)-1 := by exact sub_pos.mpr (by exact_mod_cast (show 1 < t by omega))
  have b : 0 ≤ ((K+1-t:ℕ):ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ K+1-t by omega))
  unfold gain
  dsimp only
  split_ifs <;> positivity

theorem first_pos (hK : 2 ≤ K) : 0 < (M K 1).det := by
  rw [initial hK 1 0]
  have e := trees hK 1 0 (top hK 0)
  have h : 0 < ratio K := by unfold ratio; split <;> positivity
  have hp : 0 < ∏ i, ((base hK 1 0).deg i : ℝ) := prod_pos fun i _ =>
    Nat.cast_pos.mpr (BalancedDigraph.deg_pos _ i)
  exact pos_of_mul_pos_right (e.symm ▸ mul_pos hp h) (Nat.cast_nonneg _)

theorem det_pos (hK : 2 ≤ K) (ht : 1 ≤ t) (hk : t ≤ K) : 0 < (M K t).det := by
  induction t with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; exact first_pos hK
    have e := ih (by omega) (by omega)
    rw [step (show 2 ≤ n+1 by omega) hk e]
    exact mul_pos e (add_pos_of_pos_of_nonneg one_pos (gain_nonneg (by omega) hk))

def multiplier (K t : ℕ) : ℝ :=
  let l := K+1-t
  if t < l then 1 + 1/((t:ℝ)*l)
  else if t = l then 1+1/(t:ℝ)
  else (1-1/(t:ℝ)^2)/(1+1/((t:ℝ)*l))

theorem step_ratio (ht : 2 ≤ t) (hk : t ≤ K) :
    (M K t).det / (t:ℝ) =
      (M K (t-1)).det / ((t-1:ℕ):ℝ) * multiplier K t := by
  have a : 0 < (t:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < t by omega))
  have b : 0 < ((K+1-t:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have h : 0 < (t:ℝ) := by linarith
  rw [step ht hk (det_pos (by omega) (by omega) (by omega)),
      Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one]
  unfold multiplier gain
  dsimp only
  split_ifs <;> field_simp <;> ring_nf
  simp

#print axioms step_ratio

theorem monotone_before (ht : 2 ≤ t) (hk : t ≤ K) (hmid : t ≤ K+1-t) :
    (M K (t-1)).det / ((t-1:ℕ):ℝ) ≤ (M K t).det / (t:ℝ) := by
  rw [step_ratio ht hk]
  have hp := det_pos (show 2 ≤ K by omega) (show 1 ≤ t-1 by omega) (by omega)
  apply le_mul_of_one_le_right (by positivity)
  simp only [multiplier]
  split_ifs <;> first | exact le_add_of_nonneg_right (by positivity) | omega

theorem half_bound (hK : 2 ≤ K) (ht : 1 ≤ t) (hk : t ≤ K) :
    ((min t ((K+1)/2) : ℕ) : ℝ) * (M K 1).det ≤ (M K t).det := by
  induction t with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; rw [min_eq_left (by omega)]; simp
    have e := ih (by omega) (by omega)
    have hp := det_pos hK (show 1 ≤ n by omega) (by omega)
    by_cases mid : n+1 ≤ (K+1)/2
    · rw [min_eq_left mid]
      rw [min_eq_left (by omega : n ≤ (K+1)/2)] at e
      have u := monotone_before (show 2 ≤ n+1 by omega) hk (by omega)
      rw [Nat.add_sub_cancel] at u
      rw [mul_comm, ← le_div_iff₀ (by positivity : (0:ℝ) < ((n+1:ℕ):ℝ))]
      rw [mul_comm] at e
      exact ((le_div_iff₀ (by positivity : (0:ℝ)<n)).mpr e).trans u
    · rw [min_eq_right (by omega : (K+1)/2 ≤ n)] at e
      rw [min_eq_right (by omega),step (by omega) hk hp]
      exact e.trans (le_mul_of_one_le_right hp.le
        (le_add_of_nonneg_right (gain_nonneg (by omega) hk)))

#print axioms half_bound
end PartialTrees
