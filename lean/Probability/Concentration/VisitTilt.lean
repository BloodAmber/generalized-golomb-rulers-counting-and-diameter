import Counting.LowerBounds.VisitBound
import Probability.Concentration.PathWeight
import Foundations.PrefixTree

namespace RulerInterval
open Finset RulerScaling WordMass Real
noncomputable section
variable {K L : ℕ}
local notation "D" => Icc L K
local notation "P" => transitionKernel (K+1) (stockR K L)
local notation "M" => stationaryMass K (inventory K L)
local notation "Z" => totalMass (K+1) (stockR K L)

lemma total_eq (hl : 1 ≤ L) :
    ∑ x ∈ D, stockR K L x = Z := by
  simp only [totalMass,RulerScaling.prefixSum,Nat.add_sub_cancel]
  refine sum_subset (fun _ hx => alphabet hl hx) ?_
  intro i _ hi
  simp [stockR,inventory,hi]

lemma total_pos (hl : 1 ≤ L) (hu : L ≤ K) : 0 < Z := by
  rw [← total_eq hl]
  apply sum_pos _ (nonempty_Icc.mpr hu)
  intro i hi
  simpa [stockR,inventory,hi] using positive_degree hl hu hi

def visits (K L j : ℕ) (t : ℝ) (g : List ℕ) : ℝ :=
  if g = [] then 1 else |stationaryMass K (inventory K L) g| *
    exp (t*((g.count j:ℝ)-1) - (exp t-1)*(g.dropLast.map (fun i => transitionKernel (K+1) (stockR K L) i j)).sum)

lemma visits_root (hl : 1 ≤ L) (hu : L ≤ K) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ x ∈ D, visits K L j t [x] ≤ 1 := by
  have hz := total_pos hl hu
  calc
    _ ≤ ∑ x ∈ D, stockR K L x / Z := by
      refine sum_le_sum fun x hx => ?_
      have he : M [x] = stockR K L x / Z := by
        simp only [stationaryMass,transProd,mul_one]; rfl
      have hn : 0 ≤ stockR K L x / Z := div_nonneg (Nat.cast_nonneg _) hz.le
      simp only [visits, List.cons_ne_nil, ↓reduceIte,he,abs_of_nonneg hn]
      apply mul_le_of_le_one_right hn
      rw [exp_le_one_iff]
      by_cases h : x = j <;> simp [h,ht]
    _ = 1 := by rw [← sum_div,total_eq hl,div_self hz.ne']

lemma visits_row (hl : 1 ≤ L) (hu : L ≤ K) {j y : ℕ} (hj : j ∈ D) (hy : y ∈ D)
    (t : ℝ) :
    ∑ x ∈ D, P y x * exp (t*(if x = j then 1 else 0) - (exp t-1)*P y j) ≤ 1 := by
  let a := (exp t-1)*P y j
  have hh (x : ℕ) : P y x * exp (t*(if x = j then 1 else 0) - a) =
      (P y x + if x = j then a else 0) / exp a := by
    rw [exp_sub,← mul_div_assoc]
    by_cases h : x = j
    · simp [h,a]; ring
    · simp [h]
  change ∑ x ∈ D, P y x * exp (t*(if x = j then 1 else 0) - a) ≤ 1
  simp only [hh,← sum_div,sum_add_distrib,stochastic hl hu hy,sum_ite_eq',hj,↓reduceIte]
  rw [div_le_iff₀ (exp_pos _),one_mul,add_comm]
  exact add_one_le_exp _

lemma visits_snoc (hl : 1 ≤ L) (hu : L ≤ K) (j : ℕ) {y : ℕ} (hy : y ∈ D)
    (t : ℝ) (p : List ℕ) (x : ℕ) :
    visits K L j t (p++[y]++[x]) = visits K L j t (p++[y]) *
      (P y x * exp (t*(if x = j then 1 else 0) - (exp t-1)*P y j)) := by
  have he : M (p++[y]++[x]) = M (p++[y]) * P y x := mass_snoc _ _ _ _ _
  simp only [visits,List.append_eq_nil_iff,List.cons_ne_nil,and_false,↓reduceIte,
    he,abs_mul,abs_of_nonneg (kernel_nn hl hu hy x),List.dropLast_concat,
    List.count_append,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
    Nat.cast_add]
  rw [mul_mul_mul_comm (|M (p++[y])|),← exp_add]
  congr 2
  by_cases h : x = j <;> simp [h] <;> ring

theorem visits_bound (hl : 1 ≤ L) (hu : L ≤ K) {j : ℕ} (hj : j ∈ D)
    {t : ℝ} (ht : 0 ≤ t) (S : List (List ℕ)) (nd : S.Nodup)
    (letters : ∀ g ∈ S, ∀ i ∈ g, i ∈ D)
    (n : ℕ) (depth : ∀ g ∈ S, g.length = n) :
    (S.map (visits K L j t)).sum ≤ 1 := by
  change _ ≤ visits K L j t []
  have hn (g) : 0 ≤ visits K L j t g := by unfold visits; split <;> positivity
  refine PrefixTree.tree_bound D _ S nd letters hn ?_ n depth
  intro p hp
  obtain ⟨g,hg,hp⟩ := hp
  induction p using List.reverseRecOn with
  | nil => exact visits_root hl hu j ht
  | append_singleton p y _ =>
    have hy := letters g hg y (hp.subset (by simp))
    simp only [visits_snoc hl hu j hy,← mul_sum]
    exact mul_le_of_le_one_right (hn _) (visits_row hl hu hj hy t)

end
end RulerInterval
#print axioms RulerInterval.visits_row
#print axioms RulerInterval.visits_bound
