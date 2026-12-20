import Counting.LowerBounds.LayerShortTail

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

def prior (k a : ℕ) (g : List ℕ) :=
  ∀ j ∈ Ioc k a, j < a → (segSums g).count j ≤ 2*j

variable {f : ℕ → ℕ}

lemma first_failure (hf : ∀ i, f i ≤ 2*i) {n : ℕ} (hex : ∃ j ∈ Ioc k n, f j + 1 ≤ (segSums g).count j) :
    ∃ j ∈ Ioc k n, prior k j g ∧ f j + 1 ≤ (segSums g).count j := by
  let S := (Ioc k n).filter (fun j => f j + 1 ≤ (segSums g).count j)
  have hs : S.Nonempty := by
    obtain ⟨j,hj,hh⟩ := hex
    exact ⟨j,mem_filter.mpr ⟨hj,hh⟩⟩
  obtain ⟨hj,hh⟩ := mem_filter.mp (S.min'_mem hs)
  refine ⟨S.min' hs,hj,?_,hh⟩
  intro i hi hlt
  by_contra! hn
  exact (not_le_of_gt hlt) (S.min'_le _ (mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,hlt.le.trans (mem_Ioc.mp hj).2⟩,by have := hf i; omega⟩))

lemma list_sum (S : Finset (List ℕ)) :
    (S.toList.map (W i)).sum = ∑ g ∈ S, W i g := by
  rw [← List.sum_toFinset _ S.nodup_toList]
  simp

theorem Profile.discard {c η : ℝ} (h : Profile k s L B w) (hw : Law J P W)
    (hi : i ∈ J) (hc : 1/2 ≤ c) (he : 0 < η)
    (n m : ℕ) (hf : ∀ i, f i ≤ 2*i) (hs : ∀ a ∈ Ioc k n, (1+η)*c*(min a (4*k):ℕ)+1 < ((f a+1:ℕ):ℝ))
    (S : Finset (List ℕ)) (hg : ∀ g ∈ S, ∀ x ∈ g, x ∈ J)
    (depth : ∀ g ∈ S, g.length = m)
    (adj : ∀ g ∈ S, AdjOk (k+1) g)
    (cap : ∀ g ∈ S, ∀ j ∈ J, (g.count j:ℝ) ≤ c*M j)
    (bad : ∀ g ∈ S, ∃ a ∈ Ioc k n, f a + 1 ≤ (segSums g).count a) :
    (∑ g ∈ S, W i g) ≤ n*exp (-(((1+η)*log (1+η)-η)*(c*k)/2)) := by
  let A := fun a => S.filter fun g => prior k a g ∧ f a + 1 ≤ (segSums g).count a
  have h1 (a) (ha : a ∈ Ioc k n) :
      (∑ g ∈ A a, W i g) ≤ exp (-(((1+η)*log (1+η)-η)*(c*k)/2)) := by
    have hh (g) (hx : g ∈ (A a).toList) := mem_filter.mp (mem_toList.mp hx : g ∈ A a)
    rw [← list_sum]
    exact h.distance_tail hw hi (mem_Ioc.mp ha).1 hc he _ (A a).nodup_toList
      (fun g hx => hg g (hh g hx).1) m (fun g hx => depth g (hh g hx).1)
      (fun g hx => adj g (hh g hx).1) (fun g hx => cap g (hh g hx).1)
      (fun g hx => (hh g hx).2.1)
      (fun g hx => (hs a ha).trans_le (Nat.cast_le.mpr (hh g hx).2.2))
  have h2 := sum_le_sum h1
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc] at h2
  apply le_trans _ (h2.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le n k)) (exp_pos _).le))
  simp only [A,sum_filter]
  rw [sum_comm (s:=Ioc k n)]
  refine sum_le_sum fun g hx => ?_
  obtain ⟨a,ha,hh⟩ := first_failure hf (bad g hx)
  have hn := hw.nonneg i hi g (hg g hx)
  apply le_trans _ (single_le_sum (fun j _ => by split <;> simp [hn]) ha)
  simp [hh]

end RulerInterval.Layers
#print axioms RulerInterval.Layers.Profile.discard
