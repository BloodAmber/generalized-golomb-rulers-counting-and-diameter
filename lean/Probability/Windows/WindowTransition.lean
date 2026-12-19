import Probability.Pairs.PairSup
noncomputable section
namespace RulerInterval
open Real Finset Filter Classical Pairs
variable {c ε : ℝ} {f : ℕ → ℕ}

def tvLimit (c : ℝ) (r : ℕ) : ℝ :=
  if r=1 then 0 else if r=2 then exp (-c)*c^⌊c⌋₊/(⌊c⌋₊.factorial:ℝ) else 1

def tvFailures (n : ℕ) (f : ℕ → ℕ) (c ε : ℝ) :=
  (sets n f).filter fun A => ∃ r : ℕ, 1 ≤ r ∧
    ε ≤ |fullTV (layer c n) r A - tvLimit c r|

theorem long_tv (hc : 0 < c) (hu : LinearUpper f c) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ A ∈ sets n f, ∀ r : ℕ, 3 ≤ r →
      |fullTV (layer c n) r A - 1| < ε := by
  filter_upwards [long_separation hc hu he] with n hn A ha r hr
  obtain ⟨S,hs,ht⟩ := hn A ha r hr
  have hb := event_le_tv (show 1 ≤ r by omega) (layer c n) A S
  rw [eventGap,testSet,hs] at hb
  have h1 := (tv_unit (show 1 ≤ r by omega) (layer c n) A).2
  rw [abs_of_nonpos (sub_nonpos.mpr h1)]
  linarith [neg_le_abs (roundedMean (layer c n) (S.indicator (fun _ => 1))-1)]

theorem all_lengths_tv (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c)
    (he : 0 < ε) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ᶠ n in atTop,
      ((tvFailures n f c ε).card:ℝ)/(sets n f).card ≤ C*exp (-a*(layer c n:ℝ)^2) := by
  obtain ⟨a,ha,h1⟩ := one_gap_tv hc hl hu (half_pos he)
  obtain ⟨b,C,hb,hC,h2⟩ := critical_pair_law hc hl hu he
  refine ⟨min a b,3+C,lt_min ha hb,by positivity,?_⟩
  filter_upwards [h1,h2,long_tv hc hu he] with n hn1 hn2 hn3
  let K := layer c n
  let B := (sets n f).filter fun A =>
    ε ≤ |RulerWindowTV.tv (empirical K A) (reference K)-tvLimit c 2|
  have hsub : tvFailures n f c ε ⊆ fullExceptions n f c (ε/2) 1 ∪ B := by
    intro A ha
    obtain ⟨ha,r,hr,hbad⟩ := mem_filter.mp ha
    rcases eq_or_ne r 1 with rfl|hr1
    · apply mem_union_left
      refine mem_filter.mpr ⟨ha,?_⟩
      by_contra! h
      have hle : fullTV K 1 A ≤ ε/2 := by
        apply ciSup_le
        intro S
        rw [eventGap,testSet,abs_sub_comm]
        exact h.2 S
      rw [tvLimit,if_pos rfl,sub_zero,abs_of_nonneg (tv_unit le_rfl _ _).1] at hbad
      exact (not_lt.mpr hbad) (hle.trans_lt (half_lt_self he))
    rcases eq_or_ne r 2 with rfl|hr2
    · apply mem_union_right
      refine mem_filter.mpr ⟨ha,?_⟩
      rwa [pair_full_tv,pairTV_eq] at hbad
    rw [tvLimit,if_neg hr1,if_neg hr2] at hbad
    exact False.elim (not_lt.mpr hbad (hn3 A ha r (by omega)))
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  have div := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hcard)
    (Nat.cast_nonneg (α:=ℝ) (sets n f).card)
  rw [Nat.cast_add,add_div] at div
  have hB : (B.card:ℝ)/(sets n f).card ≤ C*exp (-b*(K:ℝ)^2) := by
    simpa only [B,K,tvLimit,show (2:ℕ) ≠ 1 by decide,if_false,if_true] using hn2
  apply (div.trans (add_le_add hn1 hB)).trans
  rw [add_mul]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left a b)) (sq_nonneg _))) (by norm_num)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (min_le_right a b)) (sq_nonneg _))) hC

end RulerInterval
#print axioms RulerInterval.long_tv
#print axioms RulerInterval.all_lengths_tv
