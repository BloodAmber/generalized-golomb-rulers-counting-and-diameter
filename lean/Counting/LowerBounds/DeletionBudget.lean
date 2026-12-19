import Counting.LowerBounds.DeletionSize

noncomputable section
namespace RulerInterval.Deletion
open Finset Real Filter
open scoped Topology
variable {A B : Finset ℕ} {x d n : ℕ} {f g : ℕ → ℕ}

open Layers.Scale
variable {K : ℕ} {ε : ℝ}

def rounds (ε : ℝ) (K : ℕ) := ⌈12*ε*K*unit 2 K⌉₊

lemma budget (he : 0 < ε) :
    ∀ᶠ K : ℕ in atTop,
      4*log K + unit 2 K/4*(ε/(log K)^2) ≤
        unit 2 K/4/2/(3*(K:ℝ)^2)*rounds ε K ∧
      3*(unit 2 K)^2 + rounds ε K ≤ 16*ε*K*unit 2 K := by
  have ht := log_limit.inv_tendsto_atTop.pow 2
  norm_num at ht
  filter_upwards [positive,ht.eventually (gt_mem_nhds he),
    (unit_limit 5).eventually (eventually_ge_atTop (16/ε)),
    (unit_limit 2).eventually (eventually_ge_atTop 1),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (1/ε))]
    with K hk hl hu hx hr
  obtain ⟨hp,hy⟩ := hk
  have hm : 12*ε*K*unit 2 K ≤ rounds ε K := Nat.le_ceil _
  have hz : 0 < unit 2 K := by linarith
  constructor
  · have hh : 4*log K ≤ unit 2 K/4*(ε/(log K)^2) := by
      unfold unit at hu ⊢
      rw [div_le_div_iff₀ he (by positivity)] at hu
      field_simp
      first | linarith | rw [le_div_iff₀ (by positivity)]; linarith
    have hh' := mul_le_mul_of_nonneg_left hm
      (show 0 ≤ unit 2 K/4/2/(3*(K:ℝ)^2) by positivity)
    apply le_trans _ hh'
    apply le_trans (add_le_add_right hh _)
    exact le_of_eq (by unfold unit; field_simp; ring)
  · have hh : unit 2 K ≤ ε*K := by
      unfold unit
      rw [div_eq_mul_inv,mul_comm]
      exact mul_le_mul_of_nonneg_right hl.le hp.le
    have hr' := (div_le_iff₀ he).mp hr
    have h1 : 1 ≤ ε*K*unit 2 K := by
      linarith [mul_le_mul_of_nonneg_right hr' hz.le]
    have h2 : (rounds ε K:ℝ) < 12*ε*K*unit 2 K+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [mul_le_mul_of_nonneg_right hh hz.le]

end RulerInterval.Deletion
#print axioms RulerInterval.Deletion.budget
