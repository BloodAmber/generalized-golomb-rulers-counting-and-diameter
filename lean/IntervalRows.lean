import IntervalSeries
import IntervalPrices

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
    (∑ x ∈ Icc (K-y+1) K, term K δ y x) ≤ H y * exp (-δ) := by
  refine le_trans (sum_le_sum (g:=fun _ => exp (-δ)) ?_) ?_
  · intro x hx
    obtain ⟨hl,hr⟩ := mem_Icc.mp hx
    rw [h.inside (mem_Icc.mpr ⟨by omega,hr⟩),← exp_add,exp_le_exp]
    linarith [h.nn (x+y)]
  · rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    unfold height
    apply le_trans _ (le_max_right _ _)
    exact_mod_cast (show K+1-(K-y+1) ≤ min y K by omega)

lemma Ready.absorb (h : Ready K δ) (y : ℕ) :
    2/β + H y * exp (-δ) + (K:ℝ)*(exp (-(β*K))/β) ≤ H y := by
  have hδ := h.pos
  have hK := h.kpos
  have hb := h.bp
  have hsmall := h.small
  have hr : exp (-δ) ≤ 1-δ/2 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp δ)
      (by linarith : 0 ≤ 1-δ/2)]
  have hcost : (K:ℝ)*(exp (-(β*K))/β) = 1/(δ*β) := by
    rw [h.be,exp_neg,exp_log (by positivity)]
    field_simp; ring
  have hh : δ*K ≤ H y := le_max_left _ _
  have hu : 2/β + 1/(δ*β) ≤ δ*K*(δ/2) := by
    have hv := h.slack
    rw [← h.be] at hv
    apply le_of_mul_le_mul_right _ (show 0 < δ*β by positivity)
    rw [add_mul,div_mul_cancel₀ _ (by positivity : δ*β ≠ 0),
      show 2/β*(δ*β)=2*δ by field_simp; ring]
    linarith
  rw [hcost]
  linarith [mul_le_mul_of_nonneg_left hr (le_trans zero_lt_one.le (h.hp y).le),
    mul_le_mul_of_nonneg_right hh (show 0 ≤ δ/2 by positivity)]

theorem Ready.certificate (h : Ready K δ) (n : ℕ) :
    Certificate K n β W H := by
  refine ⟨h.bp.le,h.nn,fun _ hx => if_neg hx,fun x => (h.hp x).le,?_⟩
  intro y
  have nn (x : ℕ) : 0 ≤ term K δ y x :=
    mul_nonneg (lt_trans zero_lt_one (h.hp x)).le (exp_pos _).le
  apply le_trans (split_ranges _ nn n K)
  apply le_trans _ (h.absorb y)
  apply add_le_add
  · apply le_trans (split_ranges _ nn K (K-y))
    exact add_le_add ((sum_le_sum (fun x hx => h.near y hx)).trans
      (backward_series h.bp h.bs _)) (h.center y)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (forward_series h.bp K n) h.kpos.le)
    rw [mul_sum]
    exact sum_le_sum fun x hx => h.far (mem_Icc.mp hx).1 y

lemma eventually_ready (hδ : 0 < δ) (hs : δ ≤ 1) : ∀ᶠ k : ℕ in Filter.atTop, Ready k δ := by
  have h : Filter.Tendsto (fun k : ℕ => δ*k) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hδ
  filter_upwards [h.eventually (Filter.eventually_gt_atTop 1),
    ((tendsto_log_atTop.comp h).const_mul_atTop (show 0 < δ^3 by positivity)).eventually
      (Filter.eventually_ge_atTop 6)] with k hk hq
  exact ⟨hδ,hs,hk,hq⟩

end
end RulerInterval
#print axioms RulerInterval.Ready.absorb
#print axioms RulerInterval.Ready.certificate
#print axioms RulerInterval.eventually_ready
