import Counting.LowerBounds.LayerBasel

noncomputable section
namespace RulerInterval.Layers.Scale
open Finset Real Filter
open scoped Topology
variable {a b : ℝ} {N K : ℕ} {q : ℕ → ℝ}

def unit (d K : ℕ) := (K:ℝ)/(log K)^d
def radius (a : ℝ) (K : ℕ) := ⌊a*unit 1 K⌋₊
def shift (b : ℝ) (K : ℕ) := ⌊b*unit 2 K⌋₊
def center (b : ℝ) (K : ℕ) := K - shift b K
def cutoff (K : ℕ) := ⌊unit 2 K⌋₊

lemma log_limit : Tendsto (fun K : ℕ => log K) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma positive : ∀ᶠ K : ℕ in atTop, 0 < (K:ℝ) ∧ 0 < log K := by
  filter_upwards [eventually_gt_atTop 0,log_limit.eventually (eventually_gt_atTop 0)]
    with K h h' using ⟨by exact_mod_cast h,h'⟩

lemma unit_limit (d : ℕ) : Tendsto (unit d) atTop atTop := by
  have h : Tendsto (fun K : ℕ => (log K)^d/(K:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 d one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht : Tendsto (fun K : ℕ => (log K)^d/(K:ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h,?_⟩
    filter_upwards [positive] with K hk
    exact div_pos (pow_pos hk.2 _) hk.1
  simpa [unit,Function.comp_def] using tendsto_inv_nhdsGT_zero.comp ht

lemma radius_limit (ha : 0 ≤ a) :
    Tendsto (fun K => (radius a K:ℝ)/unit 1 K) atTop (𝓝 a) :=
  (tendsto_nat_floor_mul_div_atTop ha).comp (unit_limit 1)

lemma shift_limit (hb : 0 ≤ b) :
    Tendsto (fun K => (shift b K:ℝ)/unit 2 K) atTop (𝓝 b) :=
  (tendsto_nat_floor_mul_div_atTop hb).comp (unit_limit 2)

lemma cutoff_limit : Tendsto (fun K => (cutoff K:ℝ)/unit 2 K) atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp (unit_limit 2)

lemma wider {f : ℕ → ℝ} {d : ℕ}
    (hf : Tendsto (fun K => f K/unit (d+1) K) atTop (𝓝 a)) :
    Tendsto (fun K => f K/unit d K) atTop (𝓝 0) := by
  have ht := hf.mul log_limit.inv_tendsto_atTop
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [positive] with K hk
  dsimp [unit]
  rw [pow_succ]
  obtain ⟨h1,h2⟩ := hk
  field_simp
  ring

lemma coarse {f : ℕ → ℝ}
    (hf : Tendsto (fun K => f K/unit 1 K) atTop (𝓝 a)) :
    Tendsto (fun K => f K/(K:ℝ)) atTop (𝓝 0) := by
  simpa [unit] using wider (d:=0) hf

end RulerInterval.Layers.Scale
#print axioms RulerInterval.Layers.Scale.unit_limit
