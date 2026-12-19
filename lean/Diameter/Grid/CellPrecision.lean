import Diameter.Grid.CellConstant
noncomputable section
namespace RulerGrid
open Real Filter Topology
variable {p M c t : ℝ} {W G : ℕ} {f : ℕ → ℕ}

theorem precision (hp : 0 < p) (hp' : p ≤ 1) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c))
    (ht : 1 < t) (hw : 0 < W) (hm : 0 < M) (hg : 1 ≤ G) (hmg : M ≤ (G:ℝ)^p)
    (hM : M+5 ≤ t*M) (hW : (W+G:ℝ) ≤ t*W) :
    0 < lo p M W ∧ lo p M W ≤ constant p ∧ constant p ≤ hi p M W G ∧
    hi p M W G ≤ t^3*lo p M W := by
  obtain ⟨h1,h2⟩ := certified hp hp' hc hf hw hm hg hmg
  exact ⟨lo_pos p hm hw,h1,h2,narrow hp hm hw ht hM hW⟩

theorem arbitrary_precision (hp : 0 < p) (hp' : p ≤ 1) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c))
    {ε : ℝ} (he : 0 < ε) :
    ∃ (M : ℝ) (W G : ℕ), 0 < M ∧ 0 < W ∧ 1 ≤ G ∧ M ≤ (G:ℝ)^p ∧
      0 < lo p M W ∧ lo p M W ≤ constant p ∧ constant p ≤ hi p M W G ∧
      hi p M W G < (1+ε)*lo p M W := by
  have ht : Continuous (fun t : ℝ => t^3) := by fun_prop
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
  obtain ⟨t,ht',he'⟩ := (pos.and ((ht.continuousAt.eventually (gt_mem_nhds
    (show (1:ℝ)^3 < 1+ε by simpa using he))).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨m,w,g,hm,hw,hg,hmg,hu⟩ := choose_width hp ht'
  obtain ⟨h1,h2⟩ := certified hp hp' hc hf hw hm hg hmg
  have h0 := lo_pos p hm hw
  exact ⟨m,w,g,hm,hw,hg,hmg,h0,h1,h2,hu.trans_lt (mul_lt_mul_of_pos_right he' h0)⟩

end RulerGrid
#print axioms RulerGrid.diameter_formula
#print axioms RulerGrid.precision
#print axioms RulerGrid.arbitrary_precision
