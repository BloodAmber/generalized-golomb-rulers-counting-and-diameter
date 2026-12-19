import Probability.Markov.BinMass

noncomputable section
open MeasureTheory Set RulerMixing RulerWindowTV
namespace Rounding
variable {K : ℕ}

lemma unit_lower (i : Fin (K+1)) {a c : ℝ} {f : ℝ → ℝ}
    (ha : a ≤ i.val) (hf : IntegrableOn f (Ioc a ((K:ℝ)+1)))
    (hp : ∀ y, 0 ≤ f y) (hc : ∀ y ∈ bin i, c ≤ f y) :
    c ≤ ∫ y in Ioc a ((K:ℝ)+1), f y := by
  have hs : bin i ⊆ Ioc a ((K:ℝ)+1) := by
    intro y hy
    have hi : (i.val:ℝ) ≤ K := Nat.cast_le.mpr (by omega)
    exact ⟨ha.trans_lt hy.1,by linarith [hy.2]⟩
  calc
    c = ∫ _ in bin i, c := by simp [bin,setIntegral_const,Real.volume_real_Ioc]
    _ ≤ ∫ y in bin i, f y := setIntegral_mono_on
      (integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)) (hf.mono_set hs) measurableSet_Ioc hc
    _ ≤ _ := setIntegral_mono_set hf (Filter.Eventually.of_forall hp) (Filter.Eventually.of_forall hs)

lemma full_bin {i : Fin (K+1)} {x : ℝ} (hx : x ∈ bin i)
    {n : ℕ} {w : Fin (n+1) → Fin (K+1)} (hs : safe i (n+1) w)
    (h : ∀ y ∈ bin (w 0), y * markovRunFrom (refChain K) (w 0) n (Fin.tail w) ≤
      density K n (Fin.tail w) y) :
    markovRunFrom (refChain K) (w 0) n (Fin.tail w) ≤ density K (n+1) w x := by
  rw [safe] at hs
  have he : (K:ℝ)+1 ≤ (i.val:ℝ)+(w 0).val := by exact_mod_cast hs.1
  have hr := regular K n (Fin.tail w)
  rw [density]
  refine unit_lower (w 0) (by linarith [hx.1]) (part_int hr _ _ _)
    (fun y => (part_bounds hr _ y).1) (fun y hy => ?_)
  rw [part,indicator_of_mem hy,le_div_iff₀ (lt_of_le_of_lt (Nat.cast_nonneg _) hy.1),mul_comm]
  exact h y hy

lemma run_lower (n : ℕ) (i : Fin (K+1)) (w : Fin n → Fin (K+1))
    (hs : safe i n w) (x : ℝ) (hx : x ∈ bin i) :
    x * markovRunFrom (refChain K) i n w ≤ density K n w x := by
  induction n generalizing i x with
  | zero => simp [markovRunFrom,density]
  | succ n ih =>
    have hs' := hs
    rw [safe] at hs'
    refine le_trans ?_ (full_bin hx hs (ih _ _ hs'.2))
    have hd : x ≤ (refDeg K i:ℝ) := by
      have h : i.val+1 ≤ refDeg K i := by rw [refDeg_eq_min]; omega
      exact hx.2.trans (by exact_mod_cast h)
    have hp : (0:ℝ) < refDeg K i := Nat.cast_pos.mpr (refDeg_pos K i)
    have ha : refAllowed K i (w 0) := by unfold refAllowed; omega
    rw [markovRunFrom,← mul_assoc]
    apply mul_le_of_le_one_left ((isProb_markovRunFrom _ _ _).nonneg _)
    change x * refTrans K i (w 0) ≤ 1
    rw [refTrans,if_pos ha,← mul_div_assoc,mul_one,div_le_one hp]
    exact hd

#print axioms run_lower

def discrete (K r : ℕ) := markovPathFromDist (refChain K) (refStationary K) r

lemma dominance (n : ℕ) (w : Fin (n+2) → Fin (K+1))
    (hs : safe (w 0) (n+1) (Fin.tail w)) :
    discrete K (n+2) w ≤ rounded K (n+1) w := by
  have ht := hs
  rw [safe] at ht
  have hd := Nat.cast_pos (α:=ℝ) |>.mpr (refDeg_pos K (w 0))
  have hz := Nat.cast_pos (α:=ℝ) |>.mpr (refTotalDeg_pos K)
  have ha : refAllowed K (w 0) (Fin.tail w 0) := by unfold refAllowed; omega
  have he : refStationary K (w 0) * (refChain K).trans (w 0) (Fin.tail w 0) =
      1 / (refTotalDeg K : ℝ) := by
    change _ * refTrans K _ _ = _
    rw [refStationary,refTrans,if_pos ha]
    field_simp
    ring
  have h1 : 1/(refTotalDeg K:ℝ) ≤ 2/((K:ℝ)+1)^2 := by
    rw [div_le_div_iff₀ hz (by positivity),one_mul]
    exact_mod_cast total_lower K
  rw [discrete,markovPathFromDist,markovRunFrom,← mul_assoc,he,rounded]
  refine mul_le_mul h1 ?_ ((isProb_markovRunFrom _ _ _).nonneg _) (by positivity)
  have hr := regular K (n+1) (Fin.tail w)
  refine unit_lower (w 0) (by positivity) (first_int _ hr)
    (fun y => indicator_nonneg (fun z _ => (hr.bounds z).1) y) (fun y hy => ?_)
  rw [first,indicator_of_mem hy]
  exact full_bin hy hs (run_lower _ _ _ ht.2)

#print axioms dominance
end Rounding
