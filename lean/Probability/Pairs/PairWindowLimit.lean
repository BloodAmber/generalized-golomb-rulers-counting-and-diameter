import Probability.Pairs.PairOverlap

noncomputable section
namespace RulerInterval.Pairs
open Real Filter Finset Topology RulerMixing RulerWindowTV Rounding Classical
variable {c ε : ℝ} {f : ℕ → ℕ}

lemma telescope (hc : 0 < c) (k : ℕ) (hk : (k:ℝ) ≤ c) :
    ∑ j ∈ range (k+1), poisson c j * shortage c j = poisson c k := by
  induction k with
  | zero => simp [shortage]
  | succ k ih =>
    push_cast at hk
    have hh : poisson c (k+1)*(((k:ℝ)+1)/c) = poisson c k := by
      rw [poisson,poisson,Nat.factorial_succ,pow_succ]
      push_cast
      have hp := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.factorial_pos k)
      field_simp
      ring
    rw [sum_range_succ,ih (by linarith),shortage,Nat.cast_add,Nat.cast_one,
      max_eq_left (sub_nonneg.mpr ((div_le_one hc).mpr hk))]
    linarith

lemma pair_limit (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c) :
    Tendsto (fun x : Sample => deficit (discrete (layer c x.1) 2) (revWord x.2))
      (typical c f) (𝓝 (poisson c ⌊c⌋₊)) := by
  have hd := density_limit hc hl hu
  let L := ⌊c⌋₊+1
  have hh : c < (L:ℝ) := by simpa [L] using Nat.lt_floor_add_one c
  have h : Tendsto (fun x => ∑ j ∈ range L, law c x j * shortage (density c x) j)
      (typical c f) (𝓝 (∑ j ∈ range L, poisson c j * shortage c j)) := by
    apply tendsto_finset_sum
    intro j _
    apply (coefficient hc hl hu j).mul
    exact (tendsto_const_nhds.sub ((tendsto_const_nhds (x:=(j:ℝ))).div hd hc.ne')).max
      tendsto_const_nhds
  rw [show ∑ j ∈ range L, poisson c j * shortage c j = poisson c ⌊c⌋₊ from
    telescope hc _ (Nat.floor_le hc.le)] at h
  apply h.congr'
  filter_upwards [hd.eventually (lt_mem_nhds hc),hd.eventually (gt_mem_nhds hh)] with x hx hx'
  symm
  rw [overlap_formula _ _ L]
  · simp [law,density,word_length]
  · rw [word_length]; exact hx
  · rw [word_length]; exact hx'.le

def pairTV (K : ℕ) (A : Finset ℕ) := deficit (target K 2) (revWord A)

lemma rounded_limit (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c) :
    Tendsto (fun x : Sample => pairTV (layer c x.1) x.2)
      (typical c f) (𝓝 (poisson c ⌊c⌋₊)) := by
  have hk : Tendsto (fun x => size c x + 1) (typical c f) atTop :=
    tendsto_atTop_mono (fun x => le_add_of_nonneg_right zero_le_one) (size_top hc f)
  have h0 := (tendsto_const_nhds (x:=(24:ℝ))).div_atTop hk
  have h := pair_limit hc hl hu
  have h1 := h.sub h0
  have h2 := h.add h0
  rw [sub_zero] at h1
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_ <;>
    filter_upwards with x
  · exact sub_le_comm.mp (by
      have hh := (abs_le.mp (rounded_deficit (layer c x.1) (revWord x.2))).1
      simp only [Pi.sub_apply,pairTV,size]
      linarith)
  · have hh := (abs_le.mp (rounded_deficit (layer c x.1) (revWord x.2))).2
    simp only [Pi.add_apply,pairTV,size]
    linarith

theorem pair_tv_limit (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c)
    (he : 0 < ε) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ᶠ n in atTop,
      (((sets n f).filter fun A =>
        ε ≤ |pairTV (layer c n) A - poisson c ⌊c⌋₊|).card:ℝ) /
          (sets n f).card ≤ C*exp (-a*(layer c n:ℝ)^2) := by
  have hh := Metric.tendsto_nhds.mp (rounded_limit hc hl hu) ε he
  obtain ⟨a,C,ha,hC,h⟩ := hh
  refine ⟨a,C,ha,hC,?_⟩
  filter_upwards [h] with n hn
  simpa [bad,Real.dist_eq,not_lt] using hn

end RulerInterval.Pairs
#print axioms RulerInterval.Pairs.pair_tv_limit
