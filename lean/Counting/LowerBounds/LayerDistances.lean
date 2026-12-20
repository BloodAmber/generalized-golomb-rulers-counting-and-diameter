import Counting.LowerBounds.LayerProfile

noncomputable section
namespace RulerInterval.Layers
open Finset Greedy Adjacency Saturation Blend
variable {I : Finset ℕ} {k s a x y z : ℕ} {g : List ℕ}

variable {B : Finset ℕ} {w : ℕ → ℝ} {L : ℕ}
local notation "J" => Icc L (k+s)
local notation "E" => edgeMix B w
local notation "P" => kernel J B w
local notation "M" => degree J B w

theorem Profile.short (h : Profile k s L B w) (a : ℕ) :
    singles J E a + pairs J E a + (∑ j ∈ J, triplesAt J E P a j) ≤ a :=
  normalized_capacity (fun _ hi => lt_of_lt_of_le h.low (mem_Icc.mp hi).1)
    h.nonneg h.total a

theorem Profile.long (h : Profile k s L B w) {c : ℝ} (hc : 1/2 ≤ c)
    (ha : 2*k+2 ≤ a) (hg : AdjOk (k+1) g) (hi : ∀ x ∈ g, x ∈ J)
    (hv : ∀ i ∈ J, (g.count i:ℝ) ≤ c*M i)
    (hb : ∀ i ∈ Ioc k (k+6*s), (segSums g).count i ≤ 2*i) :
    tally (forecast J P a) g ≤ c*(min a (4*k):ℕ) := by
  refine forecast_budget hc h.pos h.narrow ha rfl h.low (fun _ hy => h.mass hy)
    h.bulk ?_ ?_ hg hi hv hb
  · intro y hy x _
    exact div_le_div_of_nonneg_right (h.range y x).2 (h.mass hy).1.le
  intro y _ x _ hx
  rw [kernel,h.unsupported hx,zero_div]

lemma Profile.stochastic (h : Profile k s L B w) (hy : y ∈ J) :
    ∑ x ∈ J, P y x = 1 := by
  unfold kernel
  rw [← sum_div]
  exact div_self (h.mass hy).1.ne'

lemma Profile.nn (h : Profile k s L B w) (hy : y ∈ J) (x : ℕ) :
    0 ≤ P y x := div_nonneg (h.range y x).1 (h.mass hy).1.le

end RulerInterval.Layers
#print axioms RulerInterval.Layers.Profile.short
#print axioms RulerInterval.Layers.Profile.long
