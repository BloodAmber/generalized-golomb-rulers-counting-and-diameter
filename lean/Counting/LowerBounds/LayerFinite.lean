import Counting.LowerBounds.LayerVisitTail

noncomputable section
namespace RulerInterval.Layers
open Finset Greedy Adjacency Saturation Blend
variable {I : Finset ℕ} {k s a x y z : ℕ} {g : List ℕ}
variable {B : Finset ℕ} {w : ℕ → ℝ} {L : ℕ}
local notation "J" => Icc L (k+s)
local notation "E" => edgeMix B w
local notation "P" => kernel J B w
local notation "M" => degree J B w
open Shannon Real RulerScaling WordMass
variable {i : ℕ} {W : ℕ → List ℕ → ℝ} {t : ℝ}

open Classical
local notation "A" => mixingCost k s w

def path (Q : ℕ → ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 1
  | i, j :: g => Q i j * path Q j g

lemma Profile.law (h : Profile k s L B w) : Law J P (path P) :=
  ⟨fun _ => by simp [path],fun _ _ _ => by simp [path],
    fun _ hi => h.stochastic hi,fun _ hi j _ => h.nn hi j⟩

lemma Profile.adj (h : Profile k s L B w) (hw : Law J P W)
    (hg : W i g ≠ 0) : AdjOk (k+1) g := by
  induction g generalizing i with
  | nil => trivial
  | cons x g ih =>
    rw [hw.step] at hg
    have ht := right_ne_zero_of_mul hg
    cases g with
    | nil => trivial
    | cons y g =>
      refine ⟨?_,ih ht⟩
      by_contra! hh
      exact ht (by rw [hw.step,kernel,h.unsupported (by omega : x+y ≤ k),zero_div,zero_mul])

theorem Profile.finite (h : Profile k s L B w) {n m : ℕ}
    {c η : ℝ} (hc : 1/2 ≤ c) {f : ℕ → ℕ}
    (hf : ∀ i, f i ≤ 2*i) (hu : ∀ i ∈ J, c*i < ((f i+1:ℕ):ℝ)) (he : 0 < η)
    (hs : ∀ a ∈ Ioc k n, (1+η)*c*(min a (4*k):ℕ)+1 < ((f a+1:ℕ):ℝ))
    (hspan : c*(∑ i ∈ J, M i * i) < n)
    (hlow : 1 ≤ η*(w (k+s)*L))
    (hz : 2*η*A < ∑ j ∈ J, M j)
    (hbudget : (m:ℝ) + (2*c+4)*η*A ≤ c*(∑ j ∈ J, M j)) :
    (m:ℝ) * flowEntropy J M E ≤ (∑ i ∈ J, M i) *
      (log (countFor f n m) + 1 +
       ((J).card * exp (-(log (1+η)*η*(w (k+s)*L))) +
        n*exp (-(((1+η)*log (1+η)-η)*(c*k)/2)))*(m*log (k+s:ℕ))) := by
  refine h.count h.law hc hf hu he hs hspan ?_
  intro i hi
  let good := fun g : List ℕ => ∀ j ∈ J, (g.count j:ℝ) ≤ c*M j
  let S := words J m
  let V := S.filter (fun g => ¬good g)
  let R := S.filter good
  let G := R.filter (fun g => path P i g ≠ 0)
  have hv (g) (hg : g ∈ V.toList) := mem_filter.mp (mem_toList.mp hg : g ∈ V)
  have hb : (∑ g ∈ V, path P i g) ≤
      (J).card * exp (-(log (1+η)*η*(w (k+s)*L))) := by
    rw [← list_sum]
    apply visit_tail h h.law hi he.le hlow hz m hbudget _ V.nodup_toList
      (fun g hg => (mem_words.mp (hv g hg).1).1) (fun g hg => (mem_words.mp (hv g hg).1).2)
    intro g hg
    have hh := (hv g hg).2
    unfold good at hh
    push_neg at hh
    exact hh
  have hG (g) (hg : g ∈ G) := mem_filter.mp hg
  refine ⟨G,fun g hg => (mem_filter.mp (hG g hg).1).1,
    fun g hg => h.adj h.law (hG g hg).2,fun g hg => (mem_filter.mp (hG g hg).1).2,?_⟩
  have heq : (∑ g ∈ G, path P i g) = ∑ g ∈ R, path P i g := by
    apply sum_subset (filter_subset _ _)
    intro g hg hn
    exact by_contra (fun hx => hn (mem_filter.mpr ⟨hg,hx⟩))
  have ht : (∑ g ∈ R, path P i g) + ∑ g ∈ V, path P i g = 1 :=
    (sum_filter_add_sum_filter_not S good (path P i)).trans (h.law.total m i hi)
  linarith

end RulerInterval.Layers
#print axioms RulerInterval.Layers.Profile.finite
