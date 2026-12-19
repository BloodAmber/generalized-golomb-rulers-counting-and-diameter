import Counting.LowerBounds.BlendPairs

noncomputable section
namespace RulerInterval.Blend
open Finset Real
variable {k r i j d : ℕ}

def part (k r d i j : ℕ) :=
  if i+j ≤ d ∧ d-(i+j) ∈ letters k r then edge k r i j * prob k r j (d-(i+j)) else 0

def triple (k r d : ℕ) :=
  ∑ i ∈ letters k r, ∑ j ∈ letters k r, part k r d i j

lemma part_support (hp : part k r d i j ≠ 0) :
    k + 6*r < d ∧ 2*k+2 ≤ d+j := by
  unfold part at hp
  split at hp
  · rename_i hx
    have h1 := supported (left_ne_zero_of_mul hp)
    have h2 := supported (k:=k) (r:=r) (i:=j) (j:=d-(i+j)) (by
      intro he
      exact (right_ne_zero_of_mul hp) (by simp [prob,he]))
    simp only [letters,mem_Icc] at hx
    omega
  contradiction

lemma part_le (h : Size k r) (hj : j ∈ letters k r) (d i : ℕ) :
    part k r d i j ≤ prob k r j i := by
  have hp := positive h hj
  unfold part prob
  split
  · rw [← mul_div_assoc,edge_symm k r i j]
    apply div_le_div_of_nonneg_right _ hp.le
    exact mul_le_of_le_one_right (edge_range ..).1 (edge_range ..).2
  exact div_nonneg (edge_range ..).1 hp.le

lemma triple_bound (h : Size k r) (d : ℕ) :
    triple k r d ≤ ((k+2*r+1-(2*k+2-d):ℕ):ℝ) := by
  rw [triple,sum_comm]
  let J := (letters k r).filter (fun j => 2*k+2 ≤ d+j)
  have hs : J ⊆ Icc (2*k+2-d) (k+2*r) := by
    intro j hj
    simp only [J,letters,mem_filter,mem_Icc] at hj ⊢
    omega
  have he : ∑ j ∈ letters k r, ∑ i ∈ letters k r, part k r d i j =
      ∑ j ∈ J, ∑ i ∈ letters k r, part k r d i j := by
    symm
    apply sum_subset (filter_subset _ _)
    intro j hj hn
    apply sum_eq_zero
    intro i _
    by_contra hh
    exact hn (mem_filter.mpr ⟨hj,(part_support hh).2⟩)
  rw [he]
  apply le_trans (b:=∑ _j ∈ J, (1:ℝ))
  · refine sum_le_sum fun j hj => ?_
    have hj' := (mem_filter.mp hj).1
    exact (sum_le_sum (fun i _ => part_le h hj' d i)).trans_eq (stochastic h hj')
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (by simpa only [Nat.card_Icc] using card_le_card hs)

theorem short_capacity (h : Size k r) (hd : d < 2*(k+1)) :
    single k r d + pair k r d + triple k r d ≤ d := by
  have hk := h.large
  have hr := h.pos
  have hz (hle : d ≤ k+6*r) : triple k r d = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_contra he
    exact (not_lt_of_ge hle) (part_support he).1
  by_cases h1 : d ≤ k+2*r
  · rw [hz (by omega),add_zero]
    exact boundary h h1
  rw [single,if_neg (show d ∉ letters k r by simp [letters,h1]),zero_add]
  have hp := pair_le k r d
  rw [diag,diag,if_pos (by omega : k < d),if_pos (by omega : k+2*r < d)] at hp
  by_cases h2 : d ≤ k+6*r
  · rw [hz h2,add_zero]
    apply hp.trans
    have ha : ((2*k+1-d:ℕ):ℝ) ≤ d := Nat.cast_le.mpr (by omega)
    have hb : ((2*(k+2*r)+1-d:ℕ):ℝ) ≤ d := Nat.cast_le.mpr (by omega)
    linarith
  apply (add_le_add hp (triple_bound h d)).trans
  rw [div_add',div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact_mod_cast (show 2*k+1-d + (2*(k+2*r)+1-d) + (k+2*r+1-(2*k+2-d))*2 ≤ d*2 by omega)
  norm_num

end RulerInterval.Blend
#print axioms RulerInterval.Blend.short_capacity
