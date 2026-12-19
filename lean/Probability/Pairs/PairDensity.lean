import Probability.Pairs.PairPoisson

noncomputable section
namespace RulerInterval.Pairs
open Real Filter Finset Topology RulerMixing Classical Rounding
variable {c : ℝ} {f : ℕ → ℕ}

lemma typical_size (c : ℝ) (f : ℕ → ℕ) :
    Tendsto (fun x : Sample => x.1) (typical c f) atTop := by
  apply tendsto_atTop.2
  intro i
  refine ⟨1,0,one_pos,le_rfl,?_⟩
  filter_upwards [eventually_ge_atTop i] with n hn
  simp [bad,hn]

def size (c : ℝ) (x : Sample) : ℝ := layer c x.1

lemma size_top (hc : 0 < c) (f : ℕ → ℕ) :
    Tendsto (size c) (typical c f) atTop :=
  tendsto_natCast_atTop_atTop.comp ((layer_limit hc).comp (typical_size c f))

lemma gap_ratio (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c) :
    Tendsto (fun x : Sample => (gaps x.2:ℝ)/(size c x)^2) (typical c f) (𝓝 (c/2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let b := ε/c
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b*c/4,1,by positivity,one_pos.le,?_⟩
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (layer_limit hc))
  filter_upwards [gap_limit hc hl hu hb,ht.eventually (eventually_ge_atTop 1),
    (layer_limit hc).eventually (eventually_gt_atTop 0)] with n hn hlog hk
  have hp : 0 < (layer c n:ℝ) := by positivity
  have hs : bad f {x | dist ((gaps x.2:ℝ)/size c x^2) (c/2) < ε} n ⊆
      gapExceptions n f c b := by
    intro A ha
    obtain ⟨ha,hh⟩ := mem_bad.mp ha
    refine mem_filter.mpr ⟨ha,?_⟩
    by_contra! hx
    apply hh
    change dist ((gaps A:ℝ)/(layer c n:ℝ)^2) (c/2) < ε
    rw [Real.dist_eq,div_sub' (by positivity),abs_div,abs_of_pos (pow_pos hp 2),
      div_lt_iff₀ (by positivity)]
    rw [show (layer c n:ℝ)^2*(c/2) = c*(layer c n:ℝ)^2/2 by ring]
    refine lt_of_le_of_lt hx ?_
    unfold b
    rw [show ε/c*(c*(layer c n:ℝ)^2/2) = ε*(layer c n:ℝ)^2/2 by field_simp; ring]
    linarith [show 0 < ε*(layer c n:ℝ)^2 by positivity]
  rw [div_le_iff₀' (sets_pos n f),one_mul]
  refine (Nat.cast_le.mpr (card_le_card hs)).trans (hn.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
  exact le_mul_of_one_le_right (by positivity) hlog

lemma total_upper (K : ℕ) :
    2*(refTotalDeg K:ℝ) ≤ ((K:ℝ)+1)*(K+6:ℝ) := by
  have h : ∑ i : Fin (K+1), (refDeg K i + refDeg K i.rev) ≤
      ∑ _i : Fin (K+1), (K+6) := by
    refine sum_le_sum fun i _ => ?_
    rw [refDeg_eq_min,refDeg_eq_min,Fin.val_rev]
    omega
  rw [sum_add_distrib (f:=refDeg K),show (∑ i : Fin (K+1), refDeg K i.rev) =
    ∑ i : Fin (K+1), refDeg K i from Equiv.sum_comp (Fin.revPerm) (refDeg K)] at h
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← two_mul] at h
  unfold refTotalDeg
  exact_mod_cast h

def density (c : ℝ) (x : Sample) :=
  ((gaps x.2-1:ℕ):ℝ)/(refTotalDeg (layer c x.1):ℝ)

theorem density_limit (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c) :
    Tendsto (density c) (typical c f) (𝓝 c) := by
  have hk := size_top hc f
  have hp := hk.eventually (eventually_ge_atTop 1)
  have h2 := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hk
  have h0 := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop h2
  have hT : Tendsto (fun x => (refTotalDeg (layer c x.1):ℝ)/size c x^2)
      (typical c f) (𝓝 (1/2)) := by
    have ht := (tendsto_const_nhds (x:=(7:ℝ))).div_atTop hk
    have hright := ht.const_add (1/2)
    rw [add_zero] at hright
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hright ?_ ?_
    · filter_upwards [hp] with x hx
      have h : (size c x+1)^2 ≤ 2*(refTotalDeg (layer c x.1):ℝ) := by
        unfold size; exact_mod_cast total_lower _
      rw [le_div_iff₀ (by nlinarith : 0 < size c x^2)]
      nlinarith
    · filter_upwards [hp] with x hx
      have h := total_upper (layer c x.1)
      have hx' : 0 < size c x := by linarith
      rw [div_le_iff₀ (by positivity),add_mul,
        show 7/size c x*size c x^2 = 7*size c x by field_simp; ring]
      unfold size at *
      nlinarith
  have hm := gap_ratio hc hl hu
  have hn : Tendsto (fun x => ((gaps x.2-1:ℕ):ℝ)/size c x^2)
      (typical c f) (𝓝 (c/2)) := by
    have hleft := hm.sub h0
    rw [sub_zero] at hleft
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft hm ?_ ?_
    · filter_upwards with x
      change (gaps x.2:ℝ)/size c x^2 - 1/size c x^2 ≤ _
      rw [← sub_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      rw [sub_le_iff_le_add]
      exact_mod_cast (show gaps x.2 ≤ gaps x.2-1+1 by omega)
    · filter_upwards with x
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (sq_nonneg _)
  have ht := hn.div hT (by norm_num)
  rw [show c/2/(1/2) = c by ring] at ht
  apply ht.congr'
  filter_upwards [hp] with x hx
  exact div_div_div_cancel_right₀ (by nlinarith : size c x^2 ≠ 0) _ _

end RulerInterval.Pairs
#print axioms RulerInterval.Pairs.density_limit
#print axioms RulerInterval.Pairs.gap_ratio
#print axioms RulerInterval.Pairs.total_upper
