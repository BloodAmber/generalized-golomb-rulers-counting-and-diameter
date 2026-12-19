import Probability.Pairs.PairPGF

noncomputable section
namespace RulerInterval.Pairs
open Real Filter Finset RulerMixing Rounding
variable {c ε : ℝ} {f : ℕ → ℕ}

lemma affine_error (hl : LinearLower f c) (hu : LinearUpper f c) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i : ℕ, |(f i:ℝ)-c*i| ≤ ε*i+B := by
  obtain ⟨A,α,ha,hα,hlo⟩ := hl
  obtain ⟨D,β,hd,hβ,hhi⟩ := hu
  have aux (X a : ℝ) (h : 0 < a) :
      ∀ᶠ i : ℕ in atTop, X*(i:ℝ)^(1-a) ≤ ε*i := by
    filter_upwards [(grow h).eventually (eventually_ge_atTop (X/ε)),
      eventually_gt_atTop 0] with i hi hi'
    have hp : 0 < (i:ℝ) := by positivity
    rw [rpow_sub hp,rpow_one,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hi) hp.le]
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlo.and (hhi.and ((aux A α hα).and (aux D β hβ))))
  let B := ∑ i ∈ range N, |(f i:ℝ)-c*i|
  have hb : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B,hb,fun i => ?_⟩
  by_cases hi : N ≤ i
  · obtain ⟨h1,h2,h3,h4⟩ := hN i hi
    rw [abs_le]
    constructor <;> linarith
  · have ht : |(f i:ℝ)-c*i| ≤ B := single_le_sum (f:=fun j => |(f j:ℝ)-c*j|)
      (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega : i<N))
    exact ht.trans (le_add_of_nonneg_left (by positivity))

theorem pgf_baseline (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c)
    (he : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ s ∈ Set.Icc (0:ℝ) 1,
      |baseline K f (fun j => s^j) - (refTotalDeg K:ℝ)*exp (-c*(1-s))| ≤
        ε*(refTotalDeg K:ℝ) := by
  obtain ⟨B,hb,hf⟩ := affine_error hl hu (show 0 < ε/4 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((5*c+2*B)*4/ε))] with K hk s hs
  have hZ : ((K:ℝ)+1)^2 ≤ 2*(refTotalDeg K:ℝ) := by exact_mod_cast total_lower K
  have ht : (5*c+2*B)*4/ε ≤ (K:ℝ) := hk
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp ht)
    (show 0 ≤ (K:ℝ)+1 by positivity)
  have hsum : ((K:ℝ)+1)*(5*c+2*B) ≤ ε/2*(refTotalDeg K:ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hZ he.le,
      mul_nonneg he.le (show 0 ≤ (K:ℝ)+1 by positivity)]
  have heq : (refTotalDeg K:ℝ) = ∑ y, (refDeg K y:ℝ) := by simp [refTotalDeg]
  rw [baseline,heq,sum_mul,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ y : Fin (K+1), (ε/2*(refDeg K y:ℝ)+(5*c+2*B)) := by
      apply sum_le_sum
      intro y _
      rw [predict_power,pow_zero,one_mul]
      refine (row_power hc hs _ _ (refDeg_pos K y)).trans ?_
      have hi : (y.val+1:ℝ) ≤ refDeg K y := by
        rw [refDeg_eq_min]; exact_mod_cast (show y.val+1 ≤ min (y.val+3) (K+1) by omega)
      have hj : (refDeg K y:ℝ) ≤ (y.val+1:ℝ)+2 := by
        rw [refDeg_eq_min]; exact_mod_cast (show min (y.val+3) (K+1) ≤ y.val+1+2 by omega)
      have hm := hf (y.val+1)
      push_cast at hm
      have hn := abs_le.mp hm
      rw [mul_comm (2:ℝ),← le_sub_iff_add_le',← le_div_iff₀ (by norm_num : (0:ℝ)<2),abs_le]
      constructor <;> linarith [hn.1,hn.2,mul_le_mul_of_nonneg_left hi he.le,
        mul_le_mul_of_nonneg_left hj hc.le,mul_le_mul_of_nonneg_left hi hc.le]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← heq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      linarith

end RulerInterval.Pairs
#print axioms RulerInterval.Pairs.pgf_baseline
