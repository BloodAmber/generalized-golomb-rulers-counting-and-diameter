import Probability.Concentration.WordMass
import Foundations.SegmentEnd

open Greedy Adjacency Finset Real RulerScaling
namespace WordMass
noncomputable section

lemma trans_snoc (T : ℕ) (b : ℕ → ℝ) (g : List ℕ) (y x : ℕ) :
    transProd T b (g++[y]++[x]) = transProd T b (g++[y]) * transitionKernel T b y x := by
  induction g with
  | nil => simp [transProd]
  | cons a g ih =>
    cases g with
    | nil => simp [transProd]
    | cons z zs =>
      simp only [List.cons_append,transProd] at ih ⊢
      rw [ih,mul_assoc]

lemma mass_snoc (k : ℕ) (m : ℕ → ℕ) (g : List ℕ) (y x : ℕ) :
    stationaryMass k m (g++[y]++[x]) = stationaryMass k m (g++[y]) *
      transitionKernel (k+1) (fun i => (m i:ℝ)) y x := by
  cases g with
  | nil => simp [stationaryMass,transProd]
  | cons z zs =>
    have h := trans_snoc (k+1) (fun i => (m i:ℝ)) (z::zs) y x
    simp only [List.cons_append] at h ⊢
    simp only [stationaryMass,h,mul_assoc]

def tilt (k : ℕ) (m : ℕ → ℕ) (d : ℕ) (t : ℝ) (cost : ℕ → ℝ) (g : List ℕ) : ℝ :=
  if g = [] then 1 else |stationaryMass k m g| *
    exp (t*((segSums g).count d:ℝ) - (exp t-1)*(g.dropLast.map cost).sum)

lemma tilt_nn (k : ℕ) (m : ℕ → ℕ) (d : ℕ) (t : ℝ) (cost : ℕ → ℝ) (g : List ℕ) :
    0 ≤ tilt k m d t cost g := by unfold tilt; split <;> positivity

lemma tilt_root {k d : ℕ} (m : ℕ → ℕ) (hd : k < d) (t : ℝ) (cost : ℕ → ℝ) :
    (∑ x ∈ Icc 1 k, tilt k m d t cost [x]) ≤ tilt k m d t cost [] := by
  let M := totalMass (k+1) (fun i => (m i:ℝ))
  have hM : 0 ≤ M := by
    unfold M totalMass RulerScaling.prefixSum
    exact sum_nonneg fun _ _ => Nat.cast_nonneg _
  calc
    _ = ∑ x ∈ Icc 1 k, (m x:ℝ)/M := by
      apply sum_congr rfl
      intro x hx
      have h : x ≠ d := by have := (mem_Icc.mp hx).2; omega
      simp [tilt,stationaryMass,transProd,segSums,prefixSums,h,Ne.symm h,
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg (m x)) hM),← show M = totalMass (k+1)
          (fun i => (m i:ℝ)) from rfl]
    _ ≤ _ := by
      rw [← sum_div]
      have eq : ∑ x ∈ Icc 1 k, (m x:ℝ) = M := by simp [M,totalMass,RulerScaling.prefixSum]
      rw [eq]
      by_cases h : M = 0
      · simp [h,tilt]
      · simp [h,tilt]

end
end WordMass
#print axioms WordMass.tilt_root
