import Foundations.PrefixTree
import Foundations.Greedy

open Finset Greedy Real
namespace RulerInterval
noncomputable section

def charge (w : ℕ → ℝ) (g : List ℕ) := ((segSums g).map w).sum

lemma sum_prices {K : ℕ} {w : ℕ → ℝ} (support : ∀ d, d ∉ Icc 1 K → w d = 0)
    (l : List ℕ) : (l.map w).sum = ∑ d ∈ Icc 1 K, (l.count d:ℝ)*w d := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.count_cons,beq_iff_eq,Nat.cast_add,
      Nat.cast_ite,Nat.cast_zero,Nat.cast_one,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,
      sum_ite_eq,ih]
    by_cases hx : x ∈ Icc 1 K
    · simp [hx,add_comm]
    · simp [hx,support x hx]

lemma charge_le {K : ℕ} {w : ℕ → ℝ} (hw : ∀ d, 0 ≤ w d)
    (support : ∀ d, d ∉ Icc 1 K → w d = 0)
    {g : List ℕ} {f : ℕ → ℕ} (hg : ∀ d, (segSums g).count d ≤ f d) :
    charge w g ≤ ∑ d ∈ Icc 1 K, (f d:ℝ)*w d := by
  rw [charge,sum_prices support]
  exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hg d)) (hw d)

lemma charge_step {w : ℕ → ℝ} (hw : ∀ d, 0 ≤ w d)
    {K : ℕ} (hs : ∀ d, d ∉ Icc 1 K → w d = 0) {x : ℕ} (hx : 1 ≤ x) (g : List ℕ) :
    w x + w (x+g.head?.getD K) + charge w g ≤ charge w (x::g) := by
  rw [charge,charge,segSums,List.map_append,List.sum_append]
  apply add_le_add_right
  cases g with
  | nil => simp [prefixSums,hs (x+K) (by simp;omega)]
  | cons y g =>
    rw [prefixSums,prefixSums,List.map_cons,List.map_cons,List.map_cons,
      List.sum_cons,List.sum_cons]
    rw [← add_assoc]
    exact le_add_of_nonneg_right (List.sum_nonneg (by
      intro a ha
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact hw i))

def mass (β : ℝ) (w h : ℕ → ℝ) (K : ℕ) (l : List ℕ) :=
  h (l.reverse.head?.getD K) * exp (-(β*(l.sum:ℝ) + charge w l.reverse))

lemma mass_nn {h : ℕ → ℝ} (hh : ∀ x, 0 ≤ h x) (β : ℝ) (w : ℕ → ℝ)
    (K : ℕ) (l : List ℕ) : 0 ≤ mass β w h K l :=
  mul_nonneg (hh _) (exp_pos _).le

end
end RulerInterval
#print axioms RulerInterval.charge_le
