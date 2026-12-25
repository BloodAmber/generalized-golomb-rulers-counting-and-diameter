import Counting.Optimal.ScaledIntermediate
import Diameter.Linear.PolynomialLong
import Probability.Circuits.AllLayers

noncomputable section
open Classical Finset TourFiber Greedy Real LMGraph
namespace LMScale

lemma split_tail {Ω : Type} [Fintype Ω] (P : ℕ → Ω → Prop) (A D : ℕ) (δ ε : ℝ)
    (hd : 0 ≤ δ)
    (h : ∀ d ≥ A, d < D → (Nat.card {x // P d x} : ℝ) / Nat.card Ω ≤ δ)
    (h' : (Nat.card {x // ∃ d ≥ D, P d x} : ℝ) / Nat.card Ω ≤ ε) :
    (Nat.card {x // ∃ d ≥ A, P d x} : ℝ) / Nat.card Ω ≤ D * δ + ε := by
  let T (d : ℕ) := univ.filter (P d)
  let S (a : ℕ) := univ.filter (fun x => ∃ d ≥ a, P d x)
  have sub : S A ⊆ (Ico A D).biUnion T ∪ S D := by
    intro x hx
    obtain ⟨d,ha,hp⟩ := (mem_filter.mp hx).2
    by_cases hlt : d < D
    · exact mem_union_left _ (mem_biUnion.mpr ⟨d,mem_Ico.mpr ⟨ha,hlt⟩,
        mem_filter.mpr ⟨mem_univ _,hp⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,d,le_of_not_gt hlt,hp⟩)
  have hc : (S A).card ≤ (∑ d ∈ Ico A D, (T d).card) + (S D).card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _))
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at h h' ⊢
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans ?_
  rw [Nat.cast_add, Nat.cast_sum, add_div, Finset.sum_div]
  refine add_le_add (le_trans (sum_le_sum fun d hmem =>
    h d (mem_Ico.mp hmem).1 (mem_Ico.mp hmem).2) ?_) h'
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le D A) hd

variable {K t : ℕ} (hK : 2 ≤ K) (ht : t ≤ K) (m : ℕ) [NeZero m]
local notation "N" => Rectangles.network (graph hK t (blocks K) (cutoff K)) m

include ht in
theorem joint_above (hm : m = K*(K+1)/2+t) (h30 : 30 ≤ K)
    (hl : 12000000 ≤ log K) :
    (Nat.card {s : (N).Experiment // ∃ d ≥ K+4+cutoff K, ∃ x, (N).Reads x s ∧
      d-1 ≤ (segSums (Network.readGaps weight x)).count d} : ℝ) /
      Nat.card (N).Experiment ≤ 7 / (K : ℝ)^4 := by
  let D := ⌊20 * K * log K^2⌋₊ + 1
  have hD : 20 * K * log K^2 ≤ (D : ℝ) := by
    unfold D; push_cast; exact (Nat.lt_floor_add_one _).le
  have h0 : 0 < (K : ℝ) := by positivity
  refine (split_tail (fun d s => ∃ x, (N).Reads x s ∧
    d-1 ≤ (segSums (Network.readGaps weight x)).count d) _ D (4/(K:ℝ)^10) _
    (by positivity) (fun d ha hd => scaled_intermediate hK ht m hm h30 hl d ha
      ((Nat.cast_le.mpr (Nat.le_of_lt_succ hd)).trans (Nat.floor_le (by positivity))))
    (polynomial_long (by omega) ht (blocks K) (cutoff K) m hm D (by linarith) hD)).trans ?_
  have hk : (30 : ℝ) ≤ K := by exact_mod_cast h30
  have hlk : log K ≤ (K : ℝ) := by linarith [log_le_sub_one_of_pos h0]
  have hd : (D : ℝ) ≤ (K : ℝ)^4 := by
    have h := Nat.floor_le (show 0 ≤ 20*K*log K^2 by positivity)
    unfold D; push_cast
    have h1 := pow_le_pow_left₀ (by linarith : 0 ≤ log K) hlk 2
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 20*K)
    have h3 := mul_le_mul_of_nonneg_right hk (show 0 ≤ (K : ℝ)^3 by positivity)
    linarith [one_le_pow₀ (n:=3) (show 1 ≤ (K : ℝ) by linarith)]
  have h4 : (D : ℝ) * (4 / (K : ℝ)^10) ≤ 1 / (K : ℝ)^4 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : (4 : ℝ) ≤ (K : ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ (K : ℝ)^4 by positivity),
      mul_le_mul_of_nonneg_right hh (show 0 ≤ (K : ℝ)^8 by positivity)]
  simp only [div_eq_mul_inv] at h4 ⊢
  linarith

#print axioms joint_above

lemma condition_joint {a b n k s : ℝ} (hk : 0 < k) (hn : 0 < n)
    (hb : 0 ≤ b) (hs : s ≤ k^2)
    (h : 1 ≤ 2*s*(b/n)) (ha : a/n ≤ 7/k^4) :
    a/b ≤ 14/k^2 := by
  have hp : 0 < b := lt_of_le_of_ne hb (by rintro rfl; norm_num at h)
  have h' : 1 ≤ 2*k^2*(b/n) :=
    h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  rw [← mul_div_assoc, le_div_iff₀ hn] at h'
  rw [div_le_div_iff₀ hn (by positivity)] at ha
  rw [div_le_div_iff₀ hp (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < k^2 by positivity)
  nlinarith

include ht in
theorem conditional_above (hm : m = K*(K+1)/2+t) (h30 : 30 ≤ K)
    (hl : 12000000 ≤ log K) :
    (Nat.card {s : (N).Experiment // ∃ d ≥ K+4+cutoff K, ∃ x, (N).Reads x s ∧
      d-1 ≤ (segSums (Network.readGaps weight x)).count d} : ℝ) /
      Nat.card {s : (N).Experiment // ∃ w, (N).Reads w s} ≤ 14 / (K : ℝ)^2 := by
  have hs : K*(K+1)/2 ≤ K^2 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by decide : 0 < 2)]
    nlinarith
  exact condition_joint (by positivity) (AllLayers.space_pos hK ht (blocks K) (cutoff K) m)
    (by positivity) (by exact_mod_cast hs)
    (AllLayers.uniform_lower hK ht (blocks K) (cutoff K) m hm)
    (joint_above hK ht m hm h30 hl)

#print axioms conditional_above
end LMScale
