import Counting.Complements.BandTilt
import Counting.Complements.SteinRelative

namespace ComplementPairs.Stage.Threshold
open Adjacency Greedy Finset Real
noncomputable section

def screened (K t : ℕ) := passing (K+2) (K+1) (validWords (K+2) (gaps K t))

def acceptance (K t : ℕ) :=
  fraction K t * biasPoint K t ^ (K+1-t) / extra (K+2) (gaps K t) (biasPoint K t)

lemma screened_sum (T t b : ℕ) (L : List (List ℕ)) (z : ℝ) (f : WordTest) :
    (L.map (fun w => z ^ excess T t w * (angle z b (excess T t w) * f w))).sum =
      z ^ b * ((passing T (b+t) L).map f).sum := by
  unfold passing
  induction L with
  | nil => simp
  | cons w l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    simp only [decide_eq_true_eq]
    split
    next h =>
      have he : excess T t w ≤ b := by unfold excess; omega
      rw [angle,if_pos he,List.map_cons,List.sum_cons,mul_add,← mul_assoc,← pow_add,
        Nat.add_sub_of_le he]
    next h =>
      have he : ¬excess T t w ≤ b := by unfold excess; omega
      simp [angle,he]

lemma avg_length (L : List (List ℕ)) (f : WordTest) :
    L.length * avg L f = (L.map f).sum := by
  cases L with
  | nil => simp [avg]
  | cons a l =>
    unfold avg
    exact mul_div_cancel₀ _ (Nat.cast_pos.mpr (List.length_pos_of_ne_nil (by simp))).ne'

theorem screened_identity {K t : ℕ} (ht : t ≤ K) (f : WordTest) :
    biased (K+2) (gaps K t) (biasPoint K t)
      (fun w => angle (biasPoint K t) (K+1-t) (excess (K+2) t w) * f w) =
      acceptance K t * avg (screened K t) f := by
  have he := poly_extra (sorted K t) (greedyList_pos _ _ _) (proposals_pos K t) (biasPoint K t)
  rw [poly_eval] at he
  unfold biased
  rw [he,show (gaps K t).count (K+2) = t by simp [gaps,greedyList_count,greedyCount]]
  unfold acceptance fraction screened
  dsimp only
  rw [avg,screened_sum,show K+1-t+t = K+1 by omega,← avg_length]
  ring

lemma avg_mono_word {L : List (List ℕ)} {f g : WordTest} (h : ∀ w, f w ≤ g w) :
    avg L f ≤ avg L g := by
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  induction L with
  | nil => simp
  | cons a l ih => exact add_le_add (h a) ih

lemma bias_le_one {K t : ℕ} (hk : 2 ≤ K) : biasPoint K t ≤ 1 :=
  (div_le_one (by positivity : 0 < (K:ℝ))).mpr (by exact_mod_cast min_le_left K (K+1-t))

lemma bias_mono {T : ℕ} {ws : List ℕ} {z : ℝ} (hz : 0 ≤ z) {f g : WordTest}
    (h : ∀ w, f w ≤ g w) : biased T ws z f ≤ biased T ws z g := by
  unfold biased
  apply div_le_div_of_nonneg_right
  · exact avg_mono_word fun w => mul_le_mul_of_nonneg_left (h w) (by positivity)
  · apply le_trans (b := avg (validWords T ws) (fun _ => 0))
    · simp [avg]
    · exact avg_mono_word fun _ => by positivity

lemma acceptance_lower {K t : ℕ} (hk : 2 ≤ K) (ht : t ≤ K)
    (hc : 8*amp*err K ≤ √(K:ℝ))
    (hd : 16*amp^2*err K/(radius*√(K:ℝ)) ≤ 1/2) :
    radius / (2*√(min K (K+1-t) : ℕ)) ≤ acceptance K t := by
  obtain ⟨h,ha,hf⟩ := relative_data hk ht hc
  have hl : (1:ℝ)/2 ≤ fraction K t / approx K t := by linarith [(abs_le.mp hf).1]
  have rp := radius_pos
  have he := mul_le_mul hl h (by positivity) (by linarith)
  rw [show radius / (2*√(min K (K+1-t) : ℕ)) =
    1/2 * (radius / √(min K (K+1-t) : ℕ)) by ring]
  refine he.trans_eq ?_
  unfold acceptance
  rw [← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ ha.ne']

theorem screened_bound {K t : ℕ} (hk : 2 ≤ K) (ht : t ≤ K)
    (hc : 8*amp*err K ≤ √(K:ℝ))
    (hd : 16*amp^2*err K/(radius*√(K:ℝ)) ≤ 1/2)
    (f : WordTest) (hf : ∀ w, 0 ≤ f w) :
    avg (screened K t) f ≤ 2*√(min K (K+1-t) : ℕ)/radius *
      biased (K+2) (gaps K t) (biasPoint K t) f := by
  have hb : 0 < min K (K+1-t) := by omega
  have rp := radius_pos
  have hz : 0 ≤ biasPoint K t := by unfold biasPoint; positivity
  have h0 : 0 ≤ avg (screened K t) f := by
    simpa [avg] using (avg_mono_word (L:=screened K t) (f:=fun _ => 0) hf)
  rw [div_mul_eq_mul_div,le_div_iff₀ rp,mul_comm _ radius,← div_le_iff₀' (by positivity :
    0 < 2*√(min K (K+1-t) : ℕ)),mul_div_right_comm]
  refine (mul_le_mul_of_nonneg_right (acceptance_lower hk ht hc hd) h0).trans ?_
  rw [← screened_identity ht]
  apply bias_mono hz
  intro w
  apply mul_le_of_le_one_left (hf w)
  unfold angle
  split
  · exact pow_le_one₀ hz (bias_le_one hk)
  · exact zero_le_one

end
end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.screened_identity
#print axioms ComplementPairs.Stage.Threshold.screened_bound
