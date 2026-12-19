import Counting.Interval.LinearCount
namespace RulerInterval
open Finset Filter Real
noncomputable section

def gaps (A : Finset ℕ) := A.card - 1

lemma small_family {n : ℕ} {k m : ℝ} (hk : 1 ≤ k)
    (S : Finset (Finset ℕ)) (hs : S ⊆ (range n).powerset)
    (hsmall : ∀ A ∈ S, (gaps A:ℝ) ≤ m) :
    (S.card:ℝ) ≤ exp (n/k + (m+1)*log k) := by
  let w := fun A : Finset ℕ => ∏ _i ∈ A, (1/k)
  have hp : 0 < k := by linarith
  have he (A : Finset ℕ) : w A = exp (-((A.card:ℝ)*log k)) := by
    rw [exp_neg,exp_nat_mul,exp_log hp]
    simp [w]
  have hh : (S.card:ℝ)*exp (-((m+1)*log k)) ≤ exp (n/k) := by
    calc
      _ = ∑ _A ∈ S, exp (-((m+1)*log k)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ A ∈ S, w A := by
        apply sum_le_sum
        intro A hA
        have h : (A.card:ℝ) ≤ (gaps A:ℝ)+1 := by
          exact_mod_cast (show A.card ≤ gaps A+1 by unfold gaps; omega)
        rw [he,exp_le_exp]
        exact neg_le_neg (mul_le_mul_of_nonneg_right (h.trans
          (add_le_add_right (hsmall A hA) _)) (log_nonneg hk))
      _ ≤ ∑ A ∈ (range n).powerset, w A :=
        sum_le_sum_of_subset_of_nonneg hs (fun A _ _ => (he A).symm ▸ (exp_pos _).le)
      _ = (1+1/k)^n := by
        unfold w
        rw [← prod_one_add,prod_const,card_range]
      _ ≤ (exp (1/k))^n := by
        apply pow_le_pow_left₀ (by positivity)
        linarith [add_one_le_exp (1/k)]
      _ = _ := by rw [← exp_nat_mul,← mul_div_assoc,mul_one]
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),← exp_add] at hh
  exact hh

def smallSets (n : ℕ) (f : ℕ → ℕ) (m : ℝ) :=
  (sets n f).filter (fun A => (gaps A:ℝ) ≤ m)

lemma small_count {c : ℝ} {n K : ℕ} (hc : 0 < c) (hk : 1 ≤ (K:ℝ))
    (hn : (n:ℝ) ≤ c*((K:ℝ)+1)^3/3) (f : ℕ → ℕ) (m : ℝ) :
    ((smallSets n f m).card:ℝ) ≤ exp (m*log K+(3*c+1)*(K:ℝ)^2) := by
  classical
  have hs : smallSets n f m ⊆ (range n).powerset :=
    (filter_subset _ _).trans (filter_subset _ _)
  apply le_trans (small_family hk _ hs (fun _ h => (mem_filter.mp h).2))
  have hp : 0 < (K:ℝ) := by linarith
  have ha : (n:ℝ)/K ≤ 3*c*(K:ℝ)^2 := by
    rw [div_le_iff₀ hp]
    have ht := pow_le_pow_left₀ (show 0 ≤ (K:ℝ)+1 by positivity)
      (show (K:ℝ)+1 ≤ 2*K by linarith) 3
    linarith [mul_le_mul_of_nonneg_left ht hc.le,show 0 ≤ c*(K:ℝ)^3 by positivity]
  rw [exp_le_exp]
  linarith [log_le_sub_one_of_pos hp,mul_le_mul_of_nonneg_right hk hp.le]

theorem deficit_bound {c : ℝ} {f : ℕ → ℕ}
    (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℝ,
      ((smallSets n f ((c/2-a)*(layer c n:ℝ)^2)).card:ℝ) ≤
        (sets n f).card * exp ((4*c+2-a*log (layer c n))*(layer c n:ℝ)^2) := by
  filter_upwards [linear_count hc hl hu zero_lt_one,
    (layer_limit hc).eventually (eventually_ge_atTop 1)] with n h hk
  intro a
  let K := layer c n
  have hK : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  have ht : 0 < ((sets n f).card:ℝ) := by
    classical
    apply Nat.cast_pos.mpr
    apply card_pos.mpr
    exact ⟨∅,by simp [sets,Marks.sorted,Marks.differences]⟩
  apply le_trans (small_count hc hK (layer_bracket hc n).2 f _)
  rw [← exp_log ht,← exp_add,exp_le_exp]
  unfold mainTerm at h
  linarith [(abs_le.mp h).1,show 0 ≤ c*(layer c n:ℝ)^2 by positivity]

end
end RulerInterval
#print axioms RulerInterval.small_family
#print axioms RulerInterval.deficit_bound
