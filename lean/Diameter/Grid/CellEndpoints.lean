import Diameter.Construction.CellTune
noncomputable section
namespace RulerGrid
open Real Filter Topology Sublinear
variable {p c M y : ℝ} {f : ℕ → ℕ} {W G : ℕ}

lemma denom_pos (hp : 0 < p) (hc : 0 < c) {n : ℕ} (hn : 0 < n) :
    0 < (n:ℝ)*unitScale p c n :=
  mul_pos (by positivity) (radius_pos (by positivity) (by positivity) hn)

theorem upper_value (hp : 0 < p) (hp' : p ≤ 1) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c))
    (hm : 0 < M) (hg : 1 ≤ G) (hmg : M ≤ (G:ℝ)^p)
    {L : ℝ} (hL : L ∈ values W p M) (hy : coeff p M*L*(W+G:ℝ) < y) :
    ∀ᶠ n in atTop, minimumSpan f n ∈ spans f n ∧ ratio f p c n < y := by
  obtain ⟨w,hw,hwm,rfl⟩ := hL
  obtain ⟨u,hu,hu'⟩ := tune_up hy
  have hpos := zero_lt_one.trans hu
  have hb : c/u^p < c := div_lt_self hc (one_lt_rpow hu hp)
  have ht := mesh_top (show 0 < p+1 by positivity)
    (show 0 < (p+1)*c by positivity) (mul_pos hpos (factor_pos p hm))
  filter_upwards [ht.eventually (eventual_expand hp hp' (by positivity) hb hf hw hg
    (hwm.le.trans hmg : mass W w ≤ (G:ℝ)^p)),eventually_gt_atTop 0,
    (tuned_size hp hc hm hpos (loss W)).eventually (lt_mem_nhds hu),
    (tuned_diam hp hc hm hpos (cost W w) 0 (W+G:ℝ)).eventually (gt_mem_nhds hu')]
    with n he hn hs hd
  rw [lt_div_iff₀ (by positivity),one_mul] at hs
  rw [hwm] at he
  obtain ⟨ha,hl⟩ := he n hn hs.le
  rw [sub_zero] at hd
  exact ⟨ha,(div_le_div_of_nonneg_right hl (denom_pos hp hc hn).le).trans_lt hd⟩

theorem lower_value (hp : 0 < p) (hp' : p ≤ 1) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c))
    (hw : 0 < W) (hm : 0 < M)
    (ha : ∀ᶠ n in atTop, minimumSpan f n ∈ spans f n)
    (hy : y < coeff p (M+5)*optimum W p M*W) :
    ∀ᶠ n in atTop, y < ratio f p c n := by
  obtain ⟨u,hpos,hu,hu'⟩ := tune_down hy
  have hb : c < c/u^p := (lt_div_iff₀ (by positivity)).mpr
    (mul_lt_of_lt_one_right hc (rpow_lt_one hpos.le hu hp))
  have hm' : 0 < M+5 := by positivity
  have ht := mesh_top (show 0 < p+1 by positivity)
    (show 0 < (p+1)*c by positivity) (mul_pos hpos (factor_pos p hm'))
  filter_upwards [ht.eventually (eventual_compress hp hp' hc hb hf hw hm),ha,
    eventually_gt_atTop 0,(tuned_size hp hc hm' hpos 0).eventually (gt_mem_nhds hu),
    (tuned_diam hp hc hm' hpos (optimum W p M) 2 W).eventually (lt_mem_nhds hu')]
    with n he hn' hn hs hd
  rw [sub_zero,div_lt_iff₀ (by positivity),one_mul] at hs
  exact hd.trans_le (div_le_div_of_nonneg_right (he n hn hn' hs.le) (denom_pos hp hc hn).le)

end RulerGrid
#print axioms RulerGrid.upper_value
#print axioms RulerGrid.lower_value
