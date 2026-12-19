import Counting.LowerBounds.LowerSlack

namespace RulerInterval
open Real Finset

lemma lower_error {k l η c m : ℝ} (hk : 2 ≤ k) (hl : 1 ≤ l)
    (hu : l ≤ η*k) (he : 0 < η) (hc : 0 < c)
    (hm : (c/2-(10*c+10)*η)*k^2 ≤ m) :
    c*k^2/2*(log k-1/2) ≤ m*log k - reduced c η*(k*(k+1)/4+k*l) -
      log (2*k) + (20*c+20)*η*k^2*(log k+1) := by
  have hp : 0 < k := by linarith
  have hlk := log_nonneg (show 1 ≤ k by linarith)
  have ha : k ≤ η*k^2 := by linarith [mul_le_mul_of_nonneg_right (hl.trans hu) hp.le]
  have hb := log_le_sub_one_of_pos (show 0 < 2*k by positivity)
  have hr : reduced c η ≤ c := by unfold reduced; nlinarith
  linarith [mul_le_mul_of_nonneg_right hm hlk,
    mul_le_mul_of_nonneg_right hr (show 0 ≤ k*(k+1)/4+k*l by positivity),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ c*k by positivity),
    mul_le_mul_of_nonneg_left ha hc.le,show 0 ≤ c*η*k^2 by positivity,
    show 0 ≤ (10*c+10)*η*k^2*log k by positivity]

theorem lower_scale {K L n : ℕ} {η c : ℝ} {f : ℕ → ℕ}
    (hc : 0 < c) (hk : 2 ≤ (K:ℝ)) (hl : 1 ≤ L) (hu : (L:ℝ) ≤ η*K)
    (he : 0 < η) (ht : η ≤ 1/16) (hlo : 1 ≤ η*L)
    (hm : 0 ≤ c/2-(10*c+10)*η)
    (hp : 48*log K ≤ min 1 (c/2)*η^2*L)
    (hf : ∀ i, L ≤ i → (c-η)*i ≤ (f i:ℝ))
    (hs : c*(K:ℝ)^3/3 ≤ n) (hn : (n:ℝ) ≤ (K:ℝ)^4) :
    mainTerm c K ≤ log (sets n f).card + (20*c+20)*η*(K:ℝ)^2*(log K+1) := by
  let x := (c/2-(10*c+10)*η)*(K:ℝ)^2
  let m := ⌊x⌋₊
  have hx : 0 ≤ x := mul_nonneg hm (sq_nonneg _)
  have hm' : (m:ℝ) ≤ x := Nat.floor_le hx
  have hle : x ≤ ((m+1:ℕ):ℝ) := by rw [Nat.cast_succ]; exact (Nat.lt_floor_add_one x).le
  have h1 : (L:ℝ) ≤ K := by linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) K)]
  have h2 : 2*L ≤ K+1 := by
    have hh : 2*(L:ℝ) ≤ K := by
      linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) K)]
    exact Nat.le_succ_of_le (by exact_mod_cast hh)
  have hr : c/2 ≤ reduced c η := by unfold reduced; nlinarith
  have hr' := (half_pos hc).trans_le hr
  obtain ⟨hz,hb⟩ := length_slack (by linarith : 1 ≤ (K:ℝ)) (Nat.cast_nonneg L)
    hu hc he ht hr' hlo (degree_total hl)
  have hsize := (size_slack (by linarith : 1 ≤ (K:ℝ)) hc he
    (hlo.trans (mul_le_mul_of_nonneg_left h1 he.le))).trans_le hs
  have hprob := prob_bound hk (Nat.cast_nonneg n) hn (Nat.cast_nonneg L) h1 he
    (by linarith) (show 0 < min 1 (c/2) by positivity) (min_le_left _ _)
    ((min_le_right _ _).trans hr) hp
  have hw := finite_lower hl h2 he hr' hlo hz m (by
    rw [Nat.cast_succ]; exact le_trans (add_le_add_right (add_le_add_right hm' 1) _) hb)
    hsize (capacity_slack hc he hlo hf) hprob
  exact (lower_error hk (by exact_mod_cast hl : (1:ℝ) ≤ L) hu he hc hle).trans
    (add_le_add_right hw _)

end RulerInterval
#print axioms RulerInterval.lower_scale
