import Diameter.Scaling.BandGrowth

open Real Filter Topology
namespace RulerScaling
noncomputable section

def gain (p : ℝ) := ((1/2:ℝ)^p/4)/4*(1-(3/4:ℝ)^((p-1)/4))

lemma slack_constants {p : ℝ} (hp : 1 < p) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧
      (1-gain p)*(1+e)+e ≤ 1-e ∧
      (1+e)+e ≤ (1-e)*(9/8:ℝ)^p ∧
      2*(1+e)+e ≤ (1-e)*(2:ℝ)^p := by
  have hg : 0 < gain p := by
    have ht := Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
      (by norm_num) (show 0 < (p-1)/4 by linarith)
    unfold gain
    exact mul_pos (by positivity) (sub_pos.mpr ht)
  have h1 := Real.one_lt_rpow (by norm_num : (1:ℝ) < 9/8) (show 0 < p by linarith)
  have h2 : (2:ℝ) < 2^p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hp
  have ev : ∀ᶠ e : ℝ in 𝓝 0, e < 1 ∧
      (1-gain p)*(1+e)+e < 1-e ∧
      (1+e)+e < (1-e)*(9/8:ℝ)^p ∧
      2*(1+e)+e < (1-e)*(2:ℝ)^p := by
    have aux (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (h : f 0 < g 0) :
        ∀ᶠ e in 𝓝 (0:ℝ), f e < g e := (isOpen_lt hf hg).eventually_mem h
    exact (aux id (fun _ => 1) continuous_id continuous_const (by simp)).and
      ((aux (fun e => (1-gain p)*(1+e)+e) (fun e => 1-e) (by fun_prop) (by fun_prop)
        (by dsimp; linarith)).and
      ((aux (fun e => (1+e)+e) (fun e => (1-e)*(9/8:ℝ)^p) (by fun_prop) (by fun_prop)
        (by dsimp; linarith)).and
      (aux (fun e => 2*(1+e)+e) (fun e => (1-e)*(2:ℝ)^p) (by fun_prop) (by fun_prop)
        (by dsimp; linarith))))
  have pos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,he,hs,ha,hb,hc⟩ := (pos.and (ev.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨e,he,hs,ha.le,hb.le,hc.le⟩

end
end RulerScaling
#print axioms RulerScaling.slack_constants
