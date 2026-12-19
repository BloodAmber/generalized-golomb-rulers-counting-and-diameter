import Probability.Windows.Typical

noncomputable section
open Classical Real Filter Topology LMScale Rounding
namespace Marks

def scaledGap {K : ℕ} (m : ℕ) (i : Fin (K+1)) :=
  ((i.val:ℝ)+2)/√(2*(m:ℝ))

lemma root_bounds {K m t : ℕ} (h : layer m K t) :
    (K:ℝ) ≤ √(2*(m:ℝ)) ∧ √(2*(m:ℝ)) ≤ (K:ℝ)+2 := by
  obtain ⟨ht,hm⟩ := h
  have h1 : K^2 ≤ 2*m := by
    have : K^2 ≤ K*(K+1) := by nlinarith
    have : 2*(K*(K+1)/2) = K*(K+1) := by
      rw [← Greedy.cap_lmCap_eq,Greedy.two_mul_cap_lmCap]
    omega
  have h2 : 2*m ≤ (K+2)^2 := by
    have : K*(K+1)+2*t ≤ (K+2)^2 := by nlinarith
    omega
  exact ⟨Real.le_sqrt_of_sq_le (by exact_mod_cast h1),
    Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast h2⟩⟩

lemma bin_error {m K t : ℕ} (h : layer m K t) (hk : 1 ≤ K)
    (i : Fin (K+1)) (y : ℝ) (hy : ((K:ℝ)+1)*y ∈ bin i) :
    y ∈ Set.Icc (0:ℝ) 1 ∧ scaledGap m i ∈ Set.Icc (0:ℝ) 3 ∧
    |scaledGap m i-y| ≤ 3/(K:ℝ) := by
  obtain ⟨ha,hb⟩ := root_bounds h
  have hk0 : (0:ℝ) < K := by positivity
  have hx := hk0.trans_le ha
  obtain ⟨h1,h2⟩ := hy
  have hi : (i.val:ℝ) ≤ K := Nat.cast_le.mpr (by omega)
  have hy0 : 0 ≤ y := nonneg_of_mul_nonneg_right
    ((Nat.cast_nonneg _).trans h1.le) (by positivity)
  have hy1 : y ≤ 1 := by
    by_contra! hn
    nlinarith
  refine ⟨⟨hy0,hy1⟩,⟨by unfold scaledGap; positivity,?_⟩,?_⟩
  · rw [scaledGap,div_le_iff₀ hx]
    linarith [show (1:ℝ) ≤ K by exact_mod_cast hk]
  have he : |(i.val:ℝ)+2-√(2*(m:ℝ))*y| ≤ 3 := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [scaledGap,div_sub' hx.ne',abs_div,abs_of_pos hx]
  exact div_le_div₀ (by norm_num) he hk0 ha

#print axioms bin_error

def box {r K : ℕ} (w : Fin r → Fin (K+1)) (y : Fin r → ℝ) :=
  ∀ j, ((K:ℝ)+1)*y j ∈ bin (w j)

lemma uniform_gap_error {r : ℕ} {f : (Fin r → ℝ) → ℝ} (hf : Continuous f)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ w : Fin r → Fin (index m+1), ∀ y, box w y →
    |f (fun j => scaledGap m (w j))-f y| < ε := by
  let B := Set.Icc (fun _ : Fin r => (0:ℝ)) (fun _ => (3:ℝ))
  have hu : UniformContinuousOn f B :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  have hl := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp index_limit)
    (a := (3:ℝ))
  filter_upwards [hl.eventually (gt_mem_nhds hδ),index_limit.eventually
    (eventually_ge_atTop 1)] with m hm hk
  intro w y hy
  have h (j : Fin r) := bin_error (decomposition m) hk _ _ (hy j)
  have h1 : (fun j => scaledGap m (w j)) ∈ B :=
    ⟨fun j => (h j).2.1.1,fun j => (h j).2.1.2⟩
  have h2 : y ∈ B := ⟨fun j => (h j).1.1,fun j => (h j).1.2.trans (by norm_num)⟩
  rw [← Real.dist_eq]
  refine hclose _ h1 _ h2 (lt_of_le_of_lt ?_ hm)
  exact (dist_pi_le_iff (by positivity : (0:ℝ) ≤ 3/(index m:ℝ))).mpr
    (fun j => by rw [Real.dist_eq]; exact (h j).2.2)

#print axioms uniform_gap_error
end Marks
