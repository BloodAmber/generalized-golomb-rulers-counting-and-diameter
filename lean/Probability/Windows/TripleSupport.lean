import Probability.Markov.TripleCollision
import Probability.Windows.IntervalMarginal

noncomputable section
namespace RulerInterval
open Finset Rounding RulerWindowTV LMScale Real Filter Topology
variable {K : ℕ}

def tripleSupport (A : Finset ℕ) : Finset (Fin 3 → ℕ) :=
  insert 0 ((range (gaps A-3+1)).image fun i j => (code A).2[i+j.val]?.getD 0)

def hitTest (S : Finset (Fin 3 → ℕ)) (w : Fin 3 → ℕ) : ℝ := if w ∈ S then 1 else 0

lemma sees_support (A : Finset ℕ) : windowTest (hitTest (tripleSupport A)) A = 1 := by
  rw [windowTest]
  split
  · simp [hitTest,tripleSupport]
  next h =>
    rw [empiricalRaw_eq (by decide) (by rw [word_len]; omega),word_len]
    have he : ∀ i ∈ range (gaps A-3+1),
        hitTest (tripleSupport A) (fun j => (code A).2[i+j.val]?.getD 0) = 1 := by
      intro i hi
      exact if_pos (mem_insert_of_mem (mem_image.mpr ⟨i,hi,rfl⟩))
    rw [sum_congr rfl he,sum_const,card_range,nsmul_eq_mul,mul_one,div_self (by positivity)]

lemma target_support {C : ℝ} (hc : 0 ≤ C) (S : Finset (Fin 3 → ℕ))
    (hs : (S.card:ℝ) ≤ C*((K:ℝ)+1)^2) :
    roundedMean K (hitTest S) ≤ √(4*C/((K:ℝ)+1)) + 36/((K:ℝ)+1) := by
  let g := fun w : Fin 3 → Fin (K+1) => fun i => (w i).val+1
  let T := univ.filter fun w => g w ∈ S
  have hi : Function.Injective g := by
    intro x y h
    funext i
    exact Fin.ext (Nat.add_right_cancel (congrFun h i))
  have ht : T.card ≤ S.card := by
    rw [← card_image_of_injective T hi]
    exact card_le_card (image_subset_iff.mpr fun w hw => (mem_filter.mp hw).2)
  have hb := sparse_triples hc T ((Nat.cast_le.mpr ht).trans hs)
  have hh := test_bound (target K 3) (discrete K 3) (fun w => hitTest S (g w))
    (by intro w; simp only [hitTest]; split <;> norm_num)
  rw [tv_symm] at hh
  have he : (∑ w, discrete K 3 w * hitTest S (g w)) = ∑ w ∈ T, discrete K 3 w := by
    simp [T,hitTest,mul_ite,sum_filter]
  rw [he] at hh
  change (∑ w, target K 3 w * hitTest S (g w)) ≤ _
  have hd := (le_sqrt_of_sq_le hb)
  have ha := rounded_tv K 3
  norm_num at ha
  rw [show 36/((K:ℝ)+1) = 2*(18/((K:ℝ)+1)) by ring]
  linarith

theorem triple_target {c ε : ℝ} {f : ℕ → ℕ}
    (hc : 0 < c) (hu : LinearUpper f c) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ A ∈ sets n f, roundedMean (layer c n) (hitTest (tripleSupport A)) < ε := by
  let C := c/2+3
  have htop : Tendsto (fun n => (layer c n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      (show Tendsto (fun n => (layer c n:ℝ)) atTop atTop from
        tendsto_natCast_atTop_atTop.comp (layer_limit hc))
  have hl := ((tendsto_const_nhds (x:=4*C)).div_atTop htop).sqrt.add
    ((tendsto_const_nhds (x:=(36:ℝ))).div_atTop htop)
  rw [sqrt_zero,zero_add] at hl
  filter_upwards [gap_upper hc hu zero_lt_one,hl.eventually (gt_mem_nhds he)]
    with n hgap hsmall A ha
  refine lt_of_le_of_lt
    (target_support (C:=C) (by unfold C; positivity) _ ?_) hsmall
  have hh : (tripleSupport A).card ≤ gaps A + 2 := by
    unfold tripleSupport
    refine (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans ?_))
    rw [card_range]
    omega
  apply (Nat.cast_le (α:=ℝ) |>.mpr hh).trans
  push_cast
  unfold C
  nlinarith [hgap A ha,Nat.cast_nonneg (α:=ℝ) (layer c n),
    mul_nonneg hc.le (Nat.cast_nonneg (α:=ℝ) (layer c n))]

theorem triple_separation {c ε : ℝ} {f : ℕ → ℕ}
    (hc : 0 < c) (hu : LinearUpper f c) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ A ∈ sets n f, ∃ S : Finset (Fin 3 → ℕ),
      windowTest (hitTest S) A = 1 ∧ roundedMean (layer c n) (hitTest S) < ε := by
  filter_upwards [triple_target hc hu he] with n h A ha
  exact ⟨tripleSupport A,sees_support A,h A ha⟩

end RulerInterval
#print axioms RulerInterval.triple_separation
#print axioms RulerInterval.sees_support
#print axioms RulerInterval.target_support
