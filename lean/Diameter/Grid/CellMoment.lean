import Diameter.Grid.CellShift
noncomputable section
namespace RulerGrid
open Finset Real Classical
variable {W T u v : ℕ} {w : Finset ℕ → ℝ} {p : ℝ}

def overlap (W T u v : ℕ) (P : Finset ℕ) :=
  ∑ z ∈ range (W+T), hit P u z * hit P v z

lemma hit_sum {P : Finset ℕ} (hs : P ⊆ range W) (hu : u < T) :
    ∑ z ∈ range (W+T), hit P u z = (P.card:ℝ) := by
  simpa using shifted_sum hs hu (fun _ => 1)

lemma unequal_bound (hf : feasible W p 1 w) (hp : 0 < p)
    (hu : u < T) (hv : v < u) :
    total W w (overlap W T u v) ≤ (T:ℝ)^p := by
  have he : total W w (overlap W T u v) =
      total W w (fun P => (pairs P (u-v):ℝ)) := by
    apply sum_congr rfl
    intro P hP
    rw [overlap,shifted_pairs (mem_powerset.mp (mem_filter.mp hP).1) hu hv]
  rw [he]
  apply (hf.2 _ (Nat.sub_pos_of_lt hv)).trans
  rw [one_mul]
  exact rpow_le_rpow (by positivity) (Nat.cast_le.mpr (by omega)) hp.le

lemma overlap_bound (hf : feasible W p 1 w) (hp : 0 < p)
    (hu : u < T) (hv : v < T) :
    total W w (overlap W T u v) ≤ (if u=v then mass W w else 0) + (T:ℝ)^p := by
  split
  next h =>
    subst v
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_of_eq
    apply sum_congr rfl
    intro P hP
    have hs : P ⊆ range W := mem_powerset.mp (mem_filter.mp hP).1
    change w P * overlap W T u u P = w P * (P.card:ℝ)
    rw [overlap,← hit_sum hs hu]
    congr 1
    apply sum_congr rfl
    intro z _
    unfold hit
    split <;> simp
  next h =>
    rw [zero_add]
    rcases lt_or_gt_of_ne h with h'|h'
    · have he : overlap W T u v = overlap W T v u := by
        funext P
        unfold overlap
        exact sum_congr rfl fun _ _ => mul_comm _ _
      rw [he]
      exact unequal_bound hf hp hv h'
    exact unequal_bound hf hp hu h'

def squareMass (W T : ℕ) (P : Finset ℕ) :=
  ∑ z ∈ range (W+T), (∑ u ∈ range T, hit P u z)^2

theorem square_bound (hf : feasible W p 1 w) (hp : 0 < p) (T : ℕ) :
    total W w (squareMass W T) ≤ T*(mass W w+T*(T:ℝ)^p) := by
  have he (P : Finset ℕ) : squareMass W T P =
      ∑ u ∈ range T, ∑ v ∈ range T, overlap W T u v P := by
    simp only [squareMass,sq,Finset.sum_mul_sum,overlap]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have he' : total W w (squareMass W T) =
      ∑ u ∈ range T, ∑ v ∈ range T, total W w (overlap W T u v) := by
    simp only [total,he,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he']
  apply le_trans (b:=∑ u ∈ range T, ∑ v ∈ range T,
    ((if u=v then mass W w else 0)+(T:ℝ)^p))
  · exact sum_le_sum fun u hu => sum_le_sum fun v hv =>
      overlap_bound hf hp (mem_range.mp hu) (mem_range.mp hv)
  have h (u : ℕ) (hu : u ∈ range T) : (∑ v ∈ range T,
      ((if u=v then mass W w else 0)+(T:ℝ)^p)) = mass W w+T*(T:ℝ)^p := by
    simp [sum_add_distrib,sum_ite_eq,mem_range.mp hu]
  rw [sum_congr rfl h]
  simp [mul_add]

end RulerGrid
#print axioms RulerGrid.square_bound
