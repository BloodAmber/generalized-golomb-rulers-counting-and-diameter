import Diameter.SublinearBounds.SublinearMinimum

noncomputable section
namespace Sublinear
open Real Filter Topology

variable {p c : ℝ} {f : ℕ → ℕ}

theorem scaled_limit (hp : 1-1/1000000000 ≤ p) (hp' : p ≤ 1) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c)) :
    Tendsto (scaledSpan f (p+1) c) atTop (𝓝 (c/(p+1+1))) := by
  let q := p+1
  have hq : 0 < q := by unfold q; linarith
  apply tendsto_order.2
  constructor
  · intro y hy
    have ht : Continuous (fun b : ℝ => c/q-b*(1/q-1/(q+1))) := by fun_prop
    have hy' : y < c/q-c*(1/q-1/(q+1)) := by
      rw [show c/q-c*(1/q-1/(q+1)) = c/(q+1) by ring]
      exact hy
    have pos : ∀ᶠ b : ℝ in 𝓝[>] c, c < b := self_mem_nhdsWithin
    obtain ⟨b,hb,hs⟩ := (pos.and ((ht.continuousAt.eventually
      (lt_mem_nhds hy')).filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨E,hE⟩ := lower_eventually hp hp' hc hf hb
    filter_upwards [(lower_limit hq hc b E).eventually (lt_mem_nhds hs),hE]
      with n hn h using hn.trans_le h
  · intro y hy
    have ht : Tendsto (fun a : ℝ => c*(a^(q+1)/(q+1))) (𝓝 1) (𝓝 (c/(q+1))) := by
      have h := ((tendsto_id : Tendsto id (𝓝 (1:ℝ)) (𝓝 1)).rpow_const
        (p:=q+1) (Or.inl one_ne_zero)).div_const (q+1)
      simpa [mul_div_assoc] using h.const_mul c
    have pos : ∀ᶠ a : ℝ in 𝓝[>] 1, 1 < a := self_mem_nhdsWithin
    obtain ⟨a,ha,hs⟩ := (pos.and ((ht.eventually
      (gt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds)).exists
    filter_upwards [(upper_limit hq hc (by linarith : 0 < a)).eventually (gt_mem_nhds hs),
      upper_witness hp hp' hc hf ha,eventually_gt_atTop 0] with n hn hw hn'
    obtain ⟨g,hg,hd⟩ := hw
    have hm : minimumSpan f n ≤ g.sum := Nat.sInf_le (span_mem hg)
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm)
      (rpow_pos_of_pos (radius_pos hq hc hn') (q+1)).le) (hd.trans hn)

theorem diameter_asymptotic (hp : 1-1/1000000000 ≤ p) (hp' : p ≤ 1) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (minimumSpan f n:ℝ) /
      (c/(p+2)*(((p+1)*n/c)^((p+2)/(p+1))))) atTop (𝓝 1) := by
  have hq : 0 < p+1+1 := by linarith
  have ht := (scaled_limit hp hp' hc hf).div_const (c/(p+1+1))
  rw [div_self (by positivity : c/(p+1+1) ≠ 0)] at ht
  refine ht.congr fun n => ?_
  unfold scaledSpan radius
  have h : 0 < p+1 := by linarith
  rw [← rpow_mul (by positivity),
    show 1/(p+1)*(p+1+1) = (p+2)/(p+1) by ring,show p+1+1 = p+2 by ring]
  ring

end Sublinear
#print axioms Sublinear.diameter_asymptotic
