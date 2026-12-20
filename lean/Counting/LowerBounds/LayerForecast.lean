import Counting.LowerBounds.LayerLongBudget
import Counting.LowerBounds.LayerCapacity

noncomputable section
namespace RulerInterval.Layers
open Finset Greedy Adjacency Saturation Blend
variable {I : Finset ℕ} {k s a x y z : ℕ} {g : List ℕ}

variable {d : ℕ → ℝ} {P : ℕ → ℕ → ℝ}

def forecast (I : Finset ℕ) (P : ℕ → ℕ → ℝ) (a : ℕ) (g : List ℕ) :=
  if g = [] then 0 else
    ∑ x ∈ I, if a ∈ suffixSumsPlus x g then P (g.getLast?.getD 0) x else 0

lemma step_bound
    (hp : ∀ x ∈ I, P y x ≤ 1/d y)
    (hz : ∀ x ∈ I, y+x ≤ k → P y x = 0) (g : List ℕ) (a : ℕ) :
    forecast I P a (g++[y]) ≤ ((candidates I k a y g).card:ℝ)/d y := by
  unfold forecast candidates
  rw [if_neg (by simp)]
  have ht := sum_le_sum (s:=I.filter (fun x => k < y+x ∧ a ∈ suffixSumsPlus x (g++[y])))
    (fun x hx => hp x (mem_filter.mp hx).1)
  rw [sum_const,nsmul_eq_mul,mul_one_div] at ht
  apply le_trans _ ht
  rw [sum_filter]
  refine sum_le_sum fun x hx => ?_
  simp only [List.getLast?_concat,Option.getD_some]
  by_cases hh : k < y+x
  · simp [hh]
  simp [hh,hz x hx (le_of_not_gt hh)]

theorem forecast_budget {L : ℕ} {c : ℝ} (hc : 1/2 ≤ c)
    (hk : 0 < k) (hs : 1000*s ≤ k) (ha : 2*k+2 ≤ a)
    (he : I = Icc L (k+s)) (hl : 1 ≤ L)
    (hd : ∀ y ∈ I, 0 < d y ∧ d y ≤ (k:ℝ)+s)
    (hm : (k:ℝ)^2/4 ≤ ∑ y ∈ I.filter (fun y => y+s ≤ k), d y)
    (hp : ∀ y ∈ I, ∀ x ∈ I, P y x ≤ 1/d y)
    (hz : ∀ y ∈ I, ∀ x ∈ I, y+x ≤ k → P y x = 0)
    (hg : AdjOk (k+1) g) (hi : ∀ x ∈ g, x ∈ I)
    (hv : ∀ i ∈ I, (g.count i:ℝ) ≤ c*d i)
    (hb : ∀ i ∈ Ioc k (k+6*s), (segSums g).count i ≤ 2*i) :
    tally (forecast I P a) g ≤ c*(min a (4*k):ℕ) :=
  long_budget hc hk hs ha he hl hd hm (by simp [forecast])
    (fun g y hy _ => step_bound (hp y hy) (hz y hy) g a) hg hi hv hb

end RulerInterval.Layers
#print axioms RulerInterval.Layers.forecast_budget
