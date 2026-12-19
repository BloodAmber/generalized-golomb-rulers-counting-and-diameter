import Counting.LowerBounds.BlendTree
import Counting.LowerBounds.BlendVisits

noncomputable section
namespace RulerInterval.Blend
open Finset Real
variable {k r i j d : ℕ}
local notation "D" => letters k r
local notation "P" => prob k r
local notation "d" => mass k r
local notation "M" => walk k r i

lemma visits_row (h : Size k r) {j y : ℕ} (hj : j ∈ D) (hy : y ∈ D)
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
  simp only [hh,← sum_div,sum_add_distrib,stochastic h hy,sum_ite_eq',hj,↓reduceIte]
  rw [div_le_iff₀ (exp_pos _),one_mul,add_comm]
  exact add_one_le_exp _


def visits (k r i j : ℕ) (t : ℝ) (g : List ℕ) :=
  if g = [] then 1 else |walk k r i g| *
    exp (t*((g.count j:ℝ)-1) - (exp t-1)*(g.dropLast.map (fun x => prob k r x j)).sum)

lemma visits_snoc (h : Size k r) (i j : ℕ) {y : ℕ} (hy : y ∈ D)
    (t : ℝ) (p : List ℕ) (x : ℕ) :
    visits k r i j t (p++[y]++[x]) = visits k r i j t (p++[y]) *
      (P y x * exp (t*(if x = j then 1 else 0) - (exp t-1)*P y j)) := by
  have he : walk k r i (p++[y]++[x]) = walk k r i (p++[y]) * P y x := by rw [append]; simp [last]
  simp only [visits,List.append_eq_nil_iff,List.cons_ne_nil,and_false,↓reduceIte,
    he,abs_mul,abs_of_nonneg (nn h hy x),List.dropLast_concat,
    List.count_append,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
    Nat.cast_add]
  rw [mul_mul_mul_comm (|walk k r i (p++[y])|),← exp_add]
  congr 2
  by_cases hx : x = j <;> simp [hx] <;> ring

theorem visits_bound (h : Size k r) (hi : i ∈ D) (hj : j ∈ D)
    {t : ℝ} (ht : 0 ≤ t) (S : List (List ℕ)) (nd : S.Nodup)
    (letS : ∀ g ∈ S, ∀ x ∈ g, x ∈ D)
    (n : ℕ) (depth : ∀ g ∈ S, g.length = n) :
    (S.map (visits k r i j t)).sum ≤ 1 := by
  change _ ≤ visits k r i j t []
  have hn (g) : 0 ≤ visits k r i j t g := by unfold visits; split <;> positivity
  refine PrefixTree.tree_bound D _ S nd letS hn ?_ n depth
  intro p hp
  obtain ⟨g,hg,hp⟩ := hp
  induction p using List.reverseRecOn with
  | nil =>
    rw [show visits k r i j t [] = 1 by simp [visits]]
    apply le_trans _ (stochastic h hi).le
    refine sum_le_sum fun x _ => ?_
    simp only [List.nil_append,visits,List.cons_ne_nil,↓reduceIte,walk,mul_one,
      abs_of_nonneg (nn h hi x),List.dropLast,List.map_nil,List.sum_nil,mul_zero,sub_zero]
    apply mul_le_of_le_one_right (nn h hi _)
    rw [exp_le_one_iff]
    by_cases hx : x = j <;> simp [hx,ht]
  | append_singleton p y _ =>
    have hy := letS g hg y (hp.subset (by simp))
    simp only [visits_snoc h i j hy,← mul_sum]
    exact mul_le_of_le_one_right (hn _) (visits_row h hj hy t)

end RulerInterval.Blend
#print axioms RulerInterval.Blend.visits_bound
