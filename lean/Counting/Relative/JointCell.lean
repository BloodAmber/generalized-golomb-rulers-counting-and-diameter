import Diameter.Grid.CellEnergy

namespace RulerInterval.Relative.Joint
open Finset RulerGrid
variable {A : Finset ℕ} {K : ℕ}

variable {ι : Type}

def cross (A : Finset ι) (f g : ι → ℕ) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ A, if f x = g y then 1 else 0

lemma group_cross (A : Finset ι) (I : Finset ℕ) (f g : ι → ℕ) (hs : ∀ x ∈ A, f x ∈ I) :
    cross A f g = ∑ i ∈ I, ((A.filter fun x => f x = i).card:ℝ) *
      ((A.filter fun x => g x = i).card:ℝ) := by
  unfold cross
  rw [← sum_fiberwise_of_maps_to hs]
  refine sum_congr rfl fun i _ => ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun x hx => ?_
  rw [(mem_filter.mp hx).2]
  simp [eq_comm]

lemma cross_shift (A : Finset ι) (f : ι → ℕ) (j : ℕ) :
    cross A (fun x => f x + j) f ≤ cross A f f := by
  let I := A.image f ∪ A.image (fun x => f x+j)
  have h1 : ∀ x ∈ A, f x ∈ I := fun x hx => mem_union_left _ (mem_image_of_mem _ hx)
  have h2 : ∀ x ∈ A, f x+j ∈ I := fun x hx => mem_union_right _ (mem_image_of_mem _ hx)
  have e : cross A (fun x => f x+j) (fun x => f x+j) = cross A f f := by simp [cross]
  suffices h : 2*cross A (fun x => f x+j) f ≤
      cross A (fun x => f x+j) (fun x => f x+j) + cross A f f by linarith
  rw [group_cross _ _ _ _ h2,group_cross _ _ _ _ h2,group_cross _ _ _ _ h1,
    mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (((A.filter fun x => f x+j = i).card:ℝ) - (A.filter fun x => f x = i).card)]

lemma band_sum (A D : Finset ℕ) :
    ∑ d ∈ D, (pairs A d : ℝ) =
      ∑ x ∈ A, ∑ y ∈ A, if x < y ∧ y-x ∈ D then (1:ℝ) else 0 := by
  simp only [← energy_count,energy]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : x < y <;> simp [h]

lemma within {x y : ℕ} (hk : 0 < K) (e : x/K = y/K) : y-x < K := by
  have h := Nat.div_add_mod x K
  have h' := Nat.div_add_mod y K
  rw [e] at h
  have := Nat.mod_lt y hk
  omega

lemma square_bound (hk : 0 < K) (A : Finset ℕ) :
    cross A (· / K) (· / K) ≤ A.card + 2*∑ d ∈ range K, (pairs A d : ℝ) := by
  let f (x y : ℕ) := if x < y ∧ y-x ∈ range K then (1:ℝ) else 0
  have he : (A.card:ℝ) = ∑ x ∈ A, ∑ y ∈ A, if x = y then (1:ℝ) else 0 := by simp
  rw [band_sum,he,two_mul]
  change _ ≤ _ + ((∑ x ∈ A, ∑ y ∈ A, f x y) + ∑ x ∈ A, ∑ y ∈ A, f x y)
  conv_rhs => rhs; rhs; rw [sum_comm]
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  unfold f
  simp only [mem_range]
  by_cases h : x/K = y/K
  · have := within hk h
    have := within hk h.symm
    split_ifs <;> norm_num
    omega
  · rw [if_neg h]
    split_ifs <;> norm_num


lemma carry {x y j : ℕ} (hk : 0 < K) (h : x < y) (he : (y-x)/K = j) :
    x/K+j = y/K ∨ x/K+(j+1) = y/K := by
  have e := Nat.div_add_mod (y-x) K
  rw [he] at e
  have h1 := Nat.mod_lt x hk
  have h2 := Nat.mod_lt (y-x) hk
  have h3 := Nat.mod_lt y hk
  have h4 := Nat.div_add_mod x K
  have h5 := Nat.div_add_mod y K
  have lo : K*(x/K+j) ≤ K*(y/K) + y%K := by rw [mul_add]; omega
  have hi : K*(y/K) < K*(x/K+j+2) := by rw [mul_add,mul_add]; omega
  have h6 := (Nat.mul_lt_mul_left hk).mp hi
  have h7 : x/K+j < y/K+1 := (Nat.mul_lt_mul_left hk).mp (by rw [mul_add K (y/K),mul_one]; omega)
  omega

theorem block_bound (hk : 0 < K) (A D : Finset ℕ) (j : ℕ)
    (hd : ∀ d ∈ D, d/K = j) :
    ∑ d ∈ D, (pairs A d : ℝ) ≤ 2*(A.card + 2*∑ d ∈ range K, (pairs A d : ℝ)) := by
  let f := fun x : ℕ => x/K
  apply le_trans _ (mul_le_mul_of_nonneg_left (square_bound hk A) (by norm_num : (0:ℝ) ≤ 2))
  rw [two_mul,band_sum]
  apply le_trans _ (add_le_add (cross_shift A f j) (cross_shift A f (j+1)))
  unfold cross
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  split
  · next h =>
      have e := carry hk h.1 (hd _ h.2)
      unfold f
      rcases e with h|h <;> rw [if_pos h] <;> split <;> norm_num
  · split_ifs <;> norm_num

end RulerInterval.Relative.Joint
#print axioms RulerInterval.Relative.Joint.block_bound
