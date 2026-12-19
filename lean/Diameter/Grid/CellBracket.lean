import Diameter.Grid.CellEndpoints
noncomputable section
namespace RulerGrid
open Real Filter Topology Sublinear
variable {p c M y : ℝ} {f : ℕ → ℕ} {W G : ℕ}

def lo (p M : ℝ) (W : ℕ) := coeff p (M+5)*optimum W p M*W
def hi (p M : ℝ) (W G : ℕ) := coeff p M*optimum W p M*(W+G:ℝ)

lemma lo_pos (p : ℝ) (hm : 0 < M) (hw : 0 < W) : 0 < lo p M W := by
  have h := (show 0 < M/W by positivity).trans_le (optimum_bounds hw hm p).1
  have := factor_pos p (show 0 < M+5 by positivity)
  unfold lo coeff
  positivity

theorem upper_bound (hp : 0 < p) (hp' : p ≤ 1) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c))
    (hw : 0 < W) (hm : 0 < M) (hg : 1 ≤ G) (hmg : M ≤ (G:ℝ)^p)
    (hy : hi p M W G < y) :
    ∀ᶠ n in atTop, minimumSpan f n ∈ spans f n ∧ ratio f p c n < y := by
  have h := factor_pos p hm
  have ht : 0 < coeff p M*(W+G:ℝ) := by unfold coeff; positivity
  have he (x : ℝ) : coeff p M*x*(W+G:ℝ) = x*(coeff p M*(W+G:ℝ)) := by ring
  rw [hi,he] at hy
  obtain ⟨L,hL,hlt⟩ := exists_lt_of_csInf_lt
    (show (values W p M).Nonempty from ⟨M,singleton_value hw hm.le p⟩)
    ((lt_div_iff₀ ht).mpr hy)
  exact upper_value hp hp' hc hf hm hg hmg hL (by rw [he]; exact (lt_div_iff₀ ht).mp hlt)

theorem attained (hp : 0 < p) (hp' : p ≤ 1) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, minimumSpan f n ∈ spans f n :=
  (upper_bound hp hp' hc hf (W:=1) one_pos (M:=1) one_pos (G:=1) le_rfl
    (by simp) (lt_add_one _)).mono fun _ h => h.1

theorem bracket (hp : 0 < p) (hp' : p ≤ 1) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c))
    (hw : 0 < W) (hm : 0 < M) (hg : 1 ≤ G) (hmg : M ≤ (G:ℝ)^p)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, lo p M W-ε < ratio f p c n ∧ ratio f p c n < hi p M W G+ε :=
  (lower_value hp hp' hc hf hw hm (attained hp hp' hc hf) (sub_lt_self _ he)).and
    ((upper_bound hp hp' hc hf hw hm hg hmg (lt_add_of_pos_right _ he)).mono fun _ h => h.2)

end RulerGrid
#print axioms RulerGrid.bracket
