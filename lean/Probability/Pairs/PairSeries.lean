import Probability.Pairs.PairTypical

noncomputable section
namespace RulerInterval.Pairs
open Real Filter Finset Topology
variable {p : ℕ → ℝ} {s b : ℝ}

lemma partial_gap (hp : ∀ j, 0 ≤ p j) (ht : HasSum p 1)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (h : HasSum (fun j => p j*s^j) b) (k : ℕ) :
    |b - ∑ j ∈ range (k+1), p j*s^j| ≤ s^(k+1) := by
  have hh : HasSum (fun j => if j ∈ range (k+1) then p j*s^j else 0)
      (∑ j ∈ range (k+1), p j*s^j) := by
    have h' := hasSum_sum_of_ne_finset_zero
      (s:=range (k+1)) (f:=fun j => if j ∈ range (k+1) then p j*s^j else 0)
      (fun j hj => if_neg hj)
    rwa [sum_congr (s₁:=range (k+1)) rfl (fun j hj => if_pos hj : ∀ j ∈ range (k+1), (if j ∈ range (k+1) then p j*s^j else 0) = p j*s^j)] at h'
  have hb := h.sub hh
  have h1 (j) : 0 ≤ p j*s^j - (if j ∈ range (k+1) then p j*s^j else 0) := by
    split
    · exact sub_nonneg.mpr le_rfl
    · simpa using mul_nonneg (hp j) (pow_nonneg hs.1 j)
  rw [abs_of_nonneg (hasSum_le h1 hasSum_zero hb)]
  have hu := ht.mul_right (s^(k+1))
  rw [one_mul] at hu
  refine hasSum_le (fun j => ?_) hb hu
  dsimp only
  split
  · rw [sub_self]; exact mul_nonneg (hp j) (pow_nonneg hs.1 _)
  next hn =>
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hs.1 hs.2 (le_of_not_gt (mt mem_range.mpr hn))) (hp j)

def distMass (p q : ℕ → ℝ) := (∑' j, |p j-q j|)/2

lemma mass_upper {q : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) (ht : HasSum p 1)
    (hq : ∀ j, 0 ≤ q j) (hu : HasSum q 1) (k : ℕ) :
    distMass p q ≤ 1 - ∑ j ∈ range k, min (p j) (q j) := by
  let g := fun j => if j ∈ range k then min (p j) (q j) else 0
  have hg : HasSum g (∑ j ∈ range k, min (p j) (q j)) := by
    have h := hasSum_sum_of_ne_finset_zero (s:=range k) (f:=g) (fun j hj => if_neg hj)
    rwa [sum_congr (s₁:=range k) rfl (show ∀ j ∈ range k, g j = min (p j) (q j) from fun j hj => if_pos hj)] at h
  have hh := (ht.add hu).sub (hg.mul_left 2)
  have hs : Summable (fun j => |p j-q j|) := (ht.summable.sub hu.summable).abs
  have hle : (∑' j, |p j-q j|) ≤ 1+1-2*(∑ j ∈ range k, min (p j) (q j)) := by
    refine hasSum_le (fun j => ?_) hs.hasSum hh
    dsimp only [g]
    rw [abs_le]
    split
    · constructor <;> linarith [min_le_left (p j) (q j),min_le_right (p j) (q j)]
    · constructor <;> linarith [hp j,hq j]
  unfold distMass
  linarith

end RulerInterval.Pairs
#print axioms RulerInterval.Pairs.mass_upper
#print axioms RulerInterval.Pairs.partial_gap
