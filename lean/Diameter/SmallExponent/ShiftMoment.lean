import Diameter.SmallExponent.ShiftTriangle
noncomputable section
namespace RulerGrid
open Finset Real Classical
variable {W T u v : ℕ} {w : Finset ℕ → ℝ} {p : ℝ}

lemma unequal_sharp (hf : feasible W p 1 w)
    (hu : u < T) (hv : v < u) :
    total W w (overlap W T u v) ≤ ((u-v:ℕ):ℝ)^p := by
  have he : total W w (overlap W T u v) =
      total W w (fun P => (pairs P (u-v):ℝ)) := by
    apply sum_congr rfl
    intro P hP
    rw [overlap,shifted_pairs (mem_powerset.mp (mem_filter.mp hP).1) hu hv]
  rw [he]
  simpa using hf.2 _ (Nat.sub_pos_of_lt hv)

def halfEntry (p : ℝ) (u v : ℕ) := if v < u then ((u-v:ℕ):ℝ)^p else 0

lemma overlap_sharp (hf : feasible W p 1 w) (hu : u < T) (hv : v < T) :
    total W w (overlap W T u v) ≤ (if u=v then mass W w else 0) +
      halfEntry p u v + halfEntry p v u := by
  unfold halfEntry
  rcases lt_trichotomy u v with h|h|h
  · have he : overlap W T u v = overlap W T v u := by
      funext P
      unfold overlap
      exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [he,if_neg h.ne,if_pos h,if_neg (not_lt.mpr h.le),zero_add,zero_add]
    exact unequal_sharp hf hv h
  · subst v
    simp only [lt_self_iff_false,if_false,if_true,add_zero]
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
  rw [if_neg h.ne',if_pos h,if_neg (not_lt.mpr h.le),zero_add,add_zero]
  exact unequal_sharp hf hu h

theorem square_sharp (hf : feasible W p 1 w) (hp : 0 < p) (ht : 0 < T) :
    total W w (squareMass W T) ≤ T*(mass W w+T*(T:ℝ)^p*triBudget p T) := by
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
  have h := sum_le_sum (s:=range T) fun u hu =>
    sum_le_sum (s:=range T) fun v hv => overlap_sharp hf (mem_range.mp hu) (mem_range.mp hv)
  simp only [sum_add_distrib] at h
  have hd : (∑ u ∈ range T, ∑ v ∈ range T, if u=v then mass W w else 0) = T*mass W w := by
    rw [sum_congr rfl (show ∀ u ∈ range T,
      (∑ v ∈ range T, if u=v then mass W w else 0) = mass W w from
      fun u hu => by simp [mem_range.mp hu])]
    simp
  have hs : (∑ u ∈ range T, ∑ v ∈ range T, halfEntry p v u) =
      ∑ u ∈ range T, ∑ v ∈ range T, halfEntry p u v := sum_comm
  rw [hd,hs] at h
  unfold halfEntry at h
  linarith only [h,triangle_bound hp ht]

end RulerGrid
#print axioms RulerGrid.square_sharp
