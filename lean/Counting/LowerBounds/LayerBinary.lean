import Counting.LowerBounds.LayerFinite

noncomputable section
namespace RulerInterval.Layers
open Finset Greedy Adjacency Saturation Blend
variable {I : Finset ℕ} {k s a x y z : ℕ} {g : List ℕ}
variable {B : Finset ℕ} {w : ℕ → ℝ} {L : ℕ}
local notation "J" => Icc L (k+s)
local notation "E" => edgeMix B w
local notation "P" => kernel J B w
local notation "M" => degree J B w
open Shannon Real
variable {i j : ℕ}
local notation "T" => Ioc k (k+s)
local notation "R" => Icc (s+1) (k-s)

def survival (B : Finset ℕ) (w : ℕ → ℝ) (x : ℕ) :=
  ∑ b ∈ B, if x ≤ b then w b else 0

def gain (k s : ℕ) (B : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ x ∈ Ioc k (k+s), (info (survival B w x) + info (1-survival B w x))

lemma Profile.twin (h : Profile k s L B w) (hi : i ∈ R) (hx : x ∈ T) :
    E i x = survival B w x ∧ E i (x-i) = 1-survival B w x := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  obtain ⟨h3,h4⟩ := mem_Ioc.mp hx
  have := h.narrow
  constructor
  · refine sum_congr rfl fun b hb => ?_
    obtain ⟨h5,h6⟩ := h.support b hb
    simp [block,show i ≤ b by omega,show b < i+x by omega]
  rw [eq_sub_iff_add_eq,← h.total]
  unfold edgeMix survival
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨h5,h6⟩ := h.support b hb
  by_cases ht : x ≤ b
  · simp [ht,block,show ¬b < i+(x-i) by omega]
  simp [ht,block,show i ≤ b by omega,show x-i ≤ b by omega,show b < i+(x-i) by omega]

lemma Profile.binary (h : Profile k s L B w) (hi : i ∈ R) :
    gain k s B w ≤ ∑ j ∈ J, info (E i j) := by
  let V := (T).image (fun x => x-i)
  have hl := h.small
  have := h.narrow
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  have hs : T ∪ V ⊆ J := by
    intro j hj
    simp only [V,mem_union,mem_image,mem_Ioc,mem_Icc] at *
    rcases hj with hj|⟨x,hx,rfl⟩ <;> omega
  have hd : Disjoint T V := by
    rw [disjoint_left]
    intro j hj hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    simp only [mem_Ioc] at hx hj
    omega
  have hinj : Set.InjOn (fun x => x-i) (T : Set ℕ) := by
    intro x hx y hy he
    simp only [mem_coe,mem_Ioc] at hx hy
    dsimp at he
    omega
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ =>
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (h.range i j).1
      (log_nonpos (h.range i j).1 (h.range i j).2))))
  rw [sum_union hd,show V = _ from (rfl : V = (T).image (fun x => x-i)),
    sum_image hinj,← sum_add_distrib]
  apply le_of_eq
  refine sum_congr rfl fun x hx => ?_
  unfold info
  rw [(h.twin hi hx).1,(h.twin hi hx).2]

end RulerInterval.Layers
#print axioms RulerInterval.Layers.Profile.binary
