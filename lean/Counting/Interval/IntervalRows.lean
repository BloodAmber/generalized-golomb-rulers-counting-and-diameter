import Counting.Interval.IntervalSeries
import Counting.Interval.IntervalPrices

namespace RulerInterval
open Finset Real
noncomputable section

lemma split_ranges (f : ℕ → ℝ) (hn : ∀ i, 0 ≤ f i) (n m : ℕ) :
    (∑ i ∈ Icc 1 n, f i) ≤ (∑ i ∈ Icc 1 m, f i) + ∑ i ∈ Icc (m+1) n, f i := by
  have hd : Disjoint (Icc 1 m) (Icc (m+1) n) := by
    rw [disjoint_left]
    simp only [mem_Icc]
    intros
    omega
  rw [← sum_union hd]
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [mem_union,mem_Icc] at *
    omega
  · exact fun i _ _ => hn i

variable {K : ℕ} {δ : ℝ}
local notation "H" => height K δ
local notation "W" => price K δ
local notation "β" => rate K δ

lemma Ready.center (h : Ready K δ) (y : ℕ) :
    (∑ x ∈ Icc (K-y+1) K, term K δ y x) ≤ ((min y K:ℕ):ℝ) * exp (-δ) := by
  refine le_trans (sum_le_sum (g:=fun _ => exp (-δ)) ?_) ?_
  · intro x hx
    obtain ⟨hl,hr⟩ := mem_Icc.mp hx
    rw [h.inside (mem_Icc.mpr ⟨by omega,hr⟩),← exp_add,exp_le_exp]
    linarith [h.nn (x+y)]
  · rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact_mod_cast (show K+1-(K-y+1) ≤ min y K by omega)

lemma Ready.absorb (h : Ready K δ) (y : ℕ) :
    2*(2/(β/2) + (K:ℝ)*(exp (-(β*K))/β)) +
      (((min y K:ℕ):ℝ)+3)*exp (-δ) ≤ H y := by
  have hδ := h.pos
  have hK := h.kpos
  have hb := h.bp
  have hsmall := h.small
  have hr : exp (-δ) ≤ 1-δ/2 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp δ)
      (by linarith [h.small] : 0 ≤ 1-δ/2)]
  have hcost : (K:ℝ)*(exp (-(β*K))/β) = 1/β := by
    rw [h.be,exp_neg,exp_log hK]
    field_simp
  have hu : 2*(2/(β/2)+1/β)+3 ≤ δ*K/2 := by
    have hv := h.slack
    rw [← h.be] at hv
    rw [show 2*(2/(β/2)+1/β)=10/β by field_simp; ring]
    rw [← le_sub_iff_add_le,div_le_iff₀ hb]
    linarith [h.bs]
  rw [hcost,height]
  have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ (K:ℝ)+3 by positivity)
  refine le_min ?_ ?_
  · have hk : ((min y K:ℕ):ℝ) ≤ K := by exact_mod_cast min_le_right y K
    linarith [mul_le_mul_of_nonneg_right hk (exp_pos (-δ)).le]
  · have hy : ((min y K:ℕ):ℝ) ≤ y := by exact_mod_cast min_le_left y K
    linarith [mul_le_of_le_one_right (show 0 ≤ ((min y K:ℕ):ℝ)+3 by positivity)
      (show exp (-δ) ≤ 1 by linarith),mul_pos hδ hK]

lemma Ready.row_allowance (h : Ready K δ) (y : ℕ) :
    2/(β/2) + ((min y K:ℕ):ℝ)*exp (-δ) + (K:ℝ)*(exp (-(β*K))/β) ≤ H y := by
  have hp := h.bp
  linarith [h.absorb y,exp_pos (-δ),show 0 < 2/(β/2) by positivity,
    show 0 ≤ (K:ℝ)*(exp (-(β*K))/β) by positivity]

theorem Ready.certificate (h : Ready K δ) (n : ℕ) :
    Certificate K n β W H := by
  refine ⟨h.bp.le,h.nn,fun _ hx => if_neg hx,fun x => (h.hp x).le,?_⟩
  intro y
  have nn (x : ℕ) : 0 ≤ term K δ y x :=
    mul_nonneg (lt_trans zero_lt_one (h.hp x)).le (exp_pos _).le
  apply le_trans (split_ranges _ nn n K)
  apply le_trans _ (h.row_allowance y)
  apply add_le_add
  · apply le_trans (split_ranges _ nn K (K-y))
    exact add_le_add ((sum_le_sum (fun x hx => h.near y hx)).trans
      (backward_series (half_pos h.bp) (by linarith [h.bs]) _)) (h.center y)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (forward_series h.bp K n) h.kpos.le)
    rw [mul_sum]
    exact sum_le_sum fun x hx => h.far (mem_Icc.mp hx).1 y

lemma eventually_ready (hδ : 0 < δ) (hs : δ ≤ 1) : ∀ᶠ k : ℕ in Filter.atTop, Ready k δ := by
  have h : Filter.Tendsto (fun k : ℕ => δ*k) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hδ
  filter_upwards [h.eventually (Filter.eventually_gt_atTop 1),
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hδ).eventually
      (Filter.eventually_ge_atTop 40)] with k hk hq
  exact ⟨hδ,hs,hk,hq⟩

end
end RulerInterval
#print axioms RulerInterval.Ready.absorb
#print axioms RulerInterval.Ready.certificate
#print axioms RulerInterval.eventually_ready
