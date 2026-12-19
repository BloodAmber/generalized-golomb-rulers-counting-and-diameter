import Diameter.Construction.CellSpan

noncomputable section
namespace RulerGrid
open Finset Real Filter Topology Sublinear
variable {p b c : ℝ} {f : ℕ → ℕ} {W G : ℕ} {w : Finset ℕ → ℝ}

lemma grid_decay (hp : 0 < p) {δ : ℝ} (hd : 0 < δ) (K : ℝ) :
    ∀ᶠ h : ℕ in atTop, K*h*(h:ℝ)^p*h*exp (-(δ*(h:ℝ)^p/4)) < 1 := by
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((p+2)/p)
    (δ/4) (by positivity)).comp ((tendsto_rpow_atTop hp).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)))).const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with h hh hn
  simp only [Function.comp_apply] at hh
  have hpos : 0 < (h:ℝ) := by positivity
  rw [← rpow_mul hpos.le,mul_div_cancel₀ _ hp.ne',rpow_add hpos,rpow_two] at hh
  convert hh using 1
  rw [show -(δ*(h:ℝ)^p/4) = -(δ/4)*(h:ℝ)^p by ring]
  ring

theorem eventual_expand (hp : 0 < p) (hp' : p ≤ 1) (hb : 0 < b) (hbc : b < c)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c))
    (hw : feasible W p 1 w) (hg : 1 ≤ G) (hm : mass W w ≤ (G:ℝ)^p) :
    ∀ᶠ h : ℕ in atTop, ∀ n : ℕ, 1 ≤ n →
      (n:ℝ) ≤ b*h*(h:ℝ)^p*mass W w-loss W →
      minimumSpan f n ∈ spans f n ∧
      (minimumSpan f n:ℝ) ≤ b*h*(h:ℝ)^p*cost W w*(W+G:ℝ)*h := by
  obtain ⟨u,hbu,huc⟩ := exists_between hbc
  obtain ⟨t,ht,hcost⟩ := choose_tilt hb hbu
  let δ := t*u-(exp t-1)*b
  have hd : 0 < δ := sub_pos.mpr hcost
  obtain ⟨H,hH⟩ := eventually_atTop.1 (hf.eventually (lt_mem_nhds huc))
  filter_upwards [eventually_ge_atTop H,eventually_gt_atTop 0,
    grid_decay hp hd (b*cost W w*(W+G:ℝ)*4)] with h hH' hh hsmall
  intro n hn hsize
  have hl (d : ℕ) (hd : h ≤ d) : u*(d:ℝ)^p ≤ f d := by
    have := hh.trans_le hd
    exact ((lt_div_iff₀ (by positivity)).mp (hH d (hH'.trans hd))).le
  obtain ⟨L,B,hB,hL,hcard,hf'⟩ := expand_bound (a:=δ*(h:ℝ)^p/4) hw hh hp.le hp' hg hm
    hb.le ht hcost (by convert hsmall using 1; ring) (by unfold δ; linarith) hl
  obtain ⟨ha,hu⟩ := span_upper hn hB (Nat.cast_le.mp (hsize.trans hcard)) hf'
  exact ⟨ha,(Nat.cast_le.mpr hu).trans hL⟩

end RulerGrid
#print axioms RulerGrid.eventual_expand
