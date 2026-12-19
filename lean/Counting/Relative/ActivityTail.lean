import Counting.Relative.ActivityScale

noncomputable section
namespace RulerInterval.Activity
open Greedy Finset Real Relative Filter
open scoped Classical
variable {K n j : ℕ}

def weight (K : ℕ) (t : ℝ) (j : ℕ) := exp (t*((j:ℝ) - center K))
variable {t : ℝ}

lemma Bounds.large (h : Bounds K n) : 100 ≤ loss K := by
  linarith [h.logs,(loss_bounds h.big h.logs).2.1]

lemma range_bound (h : Bounds K n) (ht : |t| ≤ log K/32) (hj : keep K j) :
    exp (-(76*loss K)) ≤ weight K t j ∧ weight K t j ≤ exp (76*loss K) := by
  have hh := (horizon_bounds h.big h.logs).2.2.1
  have hu : |t*((j:ℝ) - center K)| ≤ 76*loss K := by
    rw [abs_mul]
    apply (mul_le_mul ht hj (abs_nonneg _) ((abs_nonneg _).trans ht)).trans
    linarith [h.large,h.logs]
  simpa only [weight,exp_le_exp] using abs_le.mp hu

lemma far (h : Bounds K n) (ht : |t| ≤ log K/32) (hj : (j:ℝ) ≤ center K + horizon K)
    (hb : ¬ keep K j) :
    ((smallSets n lmCap j).card:ℝ) * weight K t j ≤
      (family n).card * exp (-(396*loss K)) := by
  have hw := (horizon_bounds h.big h.logs).2.1
  have hp : 0 ≤ log K := by linarith [h.logs]
  have hd : (horizon K:ℝ) < center K - j := by
    unfold keep at hb
    rcases lt_abs.mp (lt_of_not_ge hb) with he|he <;> linarith
  apply (mul_le_mul_of_nonneg_right (h.tail j) (exp_pos _).le).trans
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hd.le hp,
    mul_le_mul_of_nonneg_right (abs_le.mp ht).1
      (show 0 ≤ center K - j by linarith [Nat.cast_nonneg (α:=ℝ) (horizon K)]),h.large]

def discarded (K n : ℕ) := family n \ band K (family n)

theorem discarded_mass (h : Bounds K n) (ht : |t| ≤ log K/32) :
    ∑ A ∈ discarded K n, weight K t A.card ≤ (family n).card * exp (-(392*loss K)) := by
  have hs (A) (ha : A ∈ discarded K n) : A ∈ family n ∧ ¬ keep K A.card := by
    obtain ⟨hm,hb⟩ := mem_sdiff.mp ha
    exact ⟨hm,fun hx => hb (mem_filter.mpr ⟨hm,hx⟩)⟩
  have hm (A) (ha : A ∈ discarded K n) : A.card ∈ range (n+1) := by
    have he : A ⊆ range n := mem_powerset.mp (mem_filter.mp (hs A ha).1).1
    exact mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_card he))
  rw [← sum_fiberwise_of_maps_to hm]
  apply le_trans (b:=∑ _j ∈ range (n+1), ((family n).card:ℝ)*exp (-(396*loss K)))
  · refine sum_le_sum fun j _ => ?_
    let F := (discarded K n).filter fun A => A.card = j
    rcases F.eq_empty_or_nonempty with he|⟨A,ha⟩
    · change ∑ a ∈ F, _ ≤ _
      rw [he,sum_empty]
      positivity
    obtain ⟨hA,rfl⟩ := mem_filter.mp ha
    have sub : F ⊆ smallSets n lmCap A.card := by
      intro a ha'
      obtain ⟨hm',he'⟩ := mem_filter.mp ha'
      exact mem_filter.mpr ⟨(hs a hm').1,Nat.cast_le.mpr ((Nat.sub_le _ 1).trans_eq he')⟩
    apply le_trans _ (far h ht (h.high _ (hs A hA).1) (hs A hA).2)
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub))
      (exp_pos _).le)
    rw [← nsmul_eq_mul,← sum_const]
    exact le_of_eq (sum_congr rfl fun a ha' => congrArg _ (mem_filter.mp ha').2)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (mul_le_mul_of_nonneg_right h.poly (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith

end RulerInterval.Activity
#print axioms RulerInterval.Activity.discarded_mass
