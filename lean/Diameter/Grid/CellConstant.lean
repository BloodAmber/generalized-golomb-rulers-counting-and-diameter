import Diameter.Construction.CellWidth
noncomputable section
namespace RulerGrid
open Real Filter Topology
variable {p M c : ℝ} {W G : ℕ} {f : ℕ → ℕ}

def lowers (p : ℝ) : Set ℝ := {x | ∃ (M : ℝ) (W : ℕ), 0 < M ∧ 0 < W ∧ lo p M W = x}
def constant (p : ℝ) := sSup (lowers p)

lemma lowers_nonempty (p : ℝ) : (lowers p).Nonempty :=
  ⟨_,1,1,one_pos,one_pos,rfl⟩

lemma cross (hp : 0 < p) (hp' : p ≤ 1) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c))
    (hw : 0 < W) (hm : 0 < M) (hg : 1 ≤ G) (hmg : M ≤ (G:ℝ)^p) :
    hi p M W G ∈ upperBounds (lowers p) := by
  rintro _ ⟨m,w,h1,h2,rfl⟩
  by_contra! h
  obtain ⟨y,hy,hy'⟩ := exists_between h
  obtain ⟨n,hn,_,hn'⟩ := ((lower_value hp hp' hc hf h2 h1
    (attained hp hp' hc hf) hy').and (upper_bound hp hp' hc hf hw hm hg hmg hy)).exists
  exact lt_asymm hn hn'

theorem certified (hp : 0 < p) (hp' : p ≤ 1) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c))
    (hw : 0 < W) (hm : 0 < M) (hg : 1 ≤ G) (hmg : M ≤ (G:ℝ)^p) :
    lo p M W ≤ constant p ∧ constant p ≤ hi p M W G := by
  have h := cross hp hp' hc hf hw hm hg hmg
  exact ⟨le_csSup ⟨_,h⟩ (show lo p M W ∈ lowers p from ⟨M,W,hm,hw,rfl⟩),
    csSup_le (lowers_nonempty p) (fun _ hx => h hx)⟩

theorem ratio_limit (hp : 0 < p) (hp' : p ≤ 1) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c)) :
    Tendsto (ratio f p c) atTop (𝓝 (constant p)) := by
  apply tendsto_order.2
  constructor
  · intro y hy
    obtain ⟨x,hx,hy'⟩ := exists_lt_of_lt_csSup (lowers_nonempty p) hy
    obtain ⟨m,w,hm,hw,rfl⟩ := hx
    exact lower_value hp hp' hc hf hw hm (attained hp hp' hc hf) hy'
  intro y hy
  have ht : Continuous (fun t : ℝ => t^3*constant p) := by fun_prop
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
  obtain ⟨t,ht',hyt⟩ := (pos.and ((ht.continuousAt.eventually (gt_mem_nhds
    (show (1:ℝ)^3*constant p < y by simpa using hy))).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨m,w,g,hm,hw,hg,hmg,hu⟩ := choose_width hp ht'
  have hl := (certified hp hp' hc hf hw hm hg hmg).1
  have := zero_lt_one.trans ht'
  have hu' := hu.trans_lt ((mul_le_mul_of_nonneg_left hl (show 0 ≤ t^3 by positivity)).trans_lt hyt)
  exact (upper_bound hp hp' hc hf hw hm hg hmg hu').mono fun _ h => h.2

theorem diameter_formula (hp : 0 < p) (hp' : p ≤ 1) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (Sublinear.minimumSpan f n:ℝ) /
      ((n:ℝ)*((n:ℝ)/c)^(1/(p+1)))) atTop (𝓝 (constant p)) := by
  refine (ratio_limit hp hp' hc hf).congr fun n => ?_
  unfold ratio unitScale Sublinear.radius
  rw [mul_div_mul_left _ _ (show p+1 ≠ 0 by positivity)]

end RulerGrid
#print axioms RulerGrid.certified
#print axioms RulerGrid.diameter_formula
