import Counting.LowerBounds.DeletionStep

noncomputable section
namespace RulerInterval.Deletion
open Finset Real Filter
open scoped Topology
variable {A B : Finset ℕ} {x d n : ℕ} {f g : ℕ → ℕ}
variable {r M δ : ℝ} {S : Finset ℕ}

lemma iterate (hr : 0 < r) (hg : ∀ d ∈ S, r ≤ g d) (hm : 0 < M)
    (ha : (A.card:ℝ) ≤ M) (m : ℕ) :
    ∃ B ⊆ A, A.card ≤ B.card + m ∧
      potential g r S B ≤ exp (-(r/2/M)*m)*potential g r S A := by
  induction m generalizing A with
  | zero => exact ⟨A,Subset.rfl,by simp,by simp⟩
  | succ m ih =>
    by_cases hp : 0 < potential g r S A
    · obtain ⟨x,hx,hd⟩ := step hr hg hm ha hp
      have hs := erase_subset x A
      obtain ⟨B,hB,hc,hv⟩ := ih ((Nat.cast_le.mpr (card_le_card hs)).trans ha)
      refine ⟨B,hB.trans hs,?_,hv.trans ?_⟩
      · rw [card_erase_of_mem hx] at hc
        omega
      · rw [Nat.cast_succ,mul_add,mul_one,exp_add,mul_assoc]
        exact mul_le_mul_of_nonneg_left hd (exp_pos _).le
    · have he : potential g r S A = 0 := le_antisymm (le_of_not_gt hp)
        (sum_nonneg fun _ _ => nn _ _ _ _)
      exact ⟨A,Subset.rfl,by omega,by simp [he]⟩

theorem thin (hr : 0 < r) (hg : ∀ d ∈ S, r ≤ g d) (hm : 0 < M)
    (ha : (A.card:ℝ) ≤ M) (hc : ∀ d ∈ S, (hits A d:ℝ) ≤ (1+δ)*g d)
    {m : ℕ} (hn : S.card ≤ n) (ht : log ((n:ℝ)+1)+r*δ ≤ r/2/M*m) :
    ∃ B ⊆ A, A.card ≤ B.card + m ∧ ∀ d ∈ S, hits B d ≤ g d := by
  obtain ⟨B,hs,hl,hv⟩ := iterate hr hg hm ha m
  refine ⟨B,hs,hl,?_⟩
  have h0 : potential g r S A < exp (log ((n:ℝ)+1)+r*δ) := by
    rw [exp_add,exp_log (by positivity)]
    have he (d) (hd : d ∈ S) : weight g r A d ≤ exp (r*δ) := by
      unfold weight
      split
      · rw [exp_le_exp,div_mul_eq_mul_div,div_le_iff₀ (hr.trans_le (hg d hd))]
        linarith [mul_le_mul_of_nonneg_left (hc d hd) hr.le]
      · positivity
    apply lt_of_le_of_lt (sum_le_sum he)
    rw [sum_const,nsmul_eq_mul]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast (show S.card < n+1 by omega)) (exp_pos _)
  have hh : potential g r S B < 1 := by
    apply lt_of_le_of_lt hv
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_left h0 (exp_pos _))
    rw [← exp_add,exp_le_one_iff]
    linarith
  intro d hd
  by_contra! he
  have hw : 1 ≤ weight g r B d := by
    rw [weight,if_pos he,one_le_exp_iff]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (Nat.cast_le.mpr he.le))
  exact (not_le_of_gt hh) (hw.trans (single_le_sum (fun j _ => nn g r B j) hd))

end RulerInterval.Deletion
#print axioms RulerInterval.Deletion.thin
