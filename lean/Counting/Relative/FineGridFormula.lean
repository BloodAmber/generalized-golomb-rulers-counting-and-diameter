import Counting.Relative.FineCellTest

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology Classical
open LMScale (base base_large base_pow)
open Layers Marks MarkTilt
variable {K n H m S R : ℕ} {c d ε v : ℝ} {E : Set ℝ}

variable {r : ℕ}

variable {f : Reading}

def weights (K H : ℕ) :=
  (((Icc (-(K:ℤ)) (K:ℤ)) ×ˢ Icc 1 K).image
    (fun p => (p.1:ℚ) / (p.2:ℚ))).filter (grid K H)

theorem weights_spec (q : ℚ) : q ∈ weights K H ↔ grid K H q := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  refine mem_image.mpr ⟨(q.num,q.den),mem_product.mpr
    ⟨mem_Icc.mpr ?_,mem_Icc.mpr ⟨q.den_pos,h.2.1⟩⟩,q.num_div_den⟩
  have := h.1
  dsimp
  omega

theorem weights_card : (weights K H).card ≤ (2*K+1)*K := by
  refine (card_filter_le _ _).trans (card_image_le.trans ?_)
  rw [card_product,Int.card_Icc,Nat.card_Icc]
  have h : ((K:ℤ)+1- -(K:ℤ)).toNat = 2*K+1 := by omega
  rw [h]
  simp

theorem grid_test :
    certified f n r S H ↔ 0 < short H (r+1) S ∧
      ∃ q ∈ weights (layer 1 n) H, 1 ≤ f n r S H q := by
  simp only [certified,weights_spec]

theorem grid_rate (q : ℚ) :
    let L := log K
    let b := π^2/12
    Critical.rate q 0 K =
      (24+4*(q:ℝ))*L^2/K + 3/L^2*((q:ℝ)+2/L) +
      L/K + b/q + b/((q:ℝ)-3/L) + 32/((q:ℝ)^2*L) := by
  simp only [Critical.rate,Critical.factor,Soft.halfBasel,abs_zero,zero_div,
    zero_mul,one_mul,add_zero,zero_add,div_eq_mul_inv,mul_inv,inv_pow]
  ring

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.grid_test
#print axioms RulerInterval.Relative.Fine.weights_card
#print axioms RulerInterval.Relative.Fine.grid_rate
