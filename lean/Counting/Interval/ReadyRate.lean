import Counting.LowerBounds.FamilyRate
import Counting.LowerBounds.Precision
namespace RulerInterval
open Real Filter Finset
noncomputable section
variable {c : ℝ} {f : ℕ → ℕ}

lemma ready_log {K : ℕ} {δ : ℝ} (hk : 1 ≤ (K:ℝ)) (hd : 0 < δ) (hu : δ ≤ 1)
    (ht : 40 ≤ δ*log K) : Ready K δ ∧ 3 ≤ δ^2*K ∧ 1 ≤ δ*(log K+1) := by
  have hp : 0 < (K:ℝ) := by linarith
  have h2 : 1 < δ*K := by
    linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) hd.le]
  have hv := log_le_sub_one_of_pos (sqrt_pos.mpr hp)
  rw [Real.log_sqrt hp.le] at hv
  have hh : 20 ≤ δ*√(K:ℝ) := by linarith [mul_le_mul_of_nonneg_left hv hd.le]
  have hh' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 20) hh 2
  rw [mul_pow,Real.sq_sqrt hp.le] at hh'
  exact ⟨⟨hd,hu,h2,ht⟩,by linarith,by linarith⟩

theorem uniform_rate (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c) :
    ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 40 ≤ δ*log (layer c n) → ∀ (S : Finset (Finset ℕ)), S ⊆ sets n f →
      (∀ A ∈ S, A.Nonempty) → ∀ (F : List ℕ → ℕ → ℝ), (∀ g x, |F g x| ≤ 1) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1/4 →
      (∀ A ∈ S, 5*c*δ*(layer c n:ℝ)^2 ≤
        t*innovation (layer c n) F (revWord A) - gaps A*(8*t^2+2*δ)) →
      (S.card:ℝ) ≤ (sets n f).card*exp (-(c*δ)*(layer c n:ℝ)^2) := by
  obtain ⟨B,α,hb,hα,_,hf⟩ := envelope hc hu
  have hh := layer_limit hc
  filter_upwards [lower_precision hc hl,hh.eventually (upper_precision (A:=B) hc hα),
    (tendsto_natCast_atTop_atTop.comp hh).eventually
      (eventually_ge_atTop (max 3 (3*c)))] with n hm herr hk
  intro δ hd hd' hlog S hs hn F hF t ht ht' hbad
  let K := layer c n
  obtain ⟨hk3,hk4⟩ := max_le_iff.mp (show max 3 (3*c) ≤ (K:ℝ) from hk)
  obtain ⟨hr,hk2,hδ⟩ := ready_log (show 1 ≤ (K:ℝ) by linarith) hd hd' hlog
  have hx := (layer_bracket hc n).2
  apply (family_count hr hk2 hF ht ht' S hs hn hbad).trans
  apply le_trans (mul_le_mul_of_nonneg_right (volume_bound hc hk3 hk4 hx) (exp_pos _).le)
  have hp : 0 < ((sets n f).card:ℝ) := by
    classical
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨∅,by simp [sets,Marks.sorted,Marks.differences]⟩)
  rw [← exp_log hp,← exp_add,← exp_add,exp_le_exp]
  have hh' := hr.cost_bound hc.le (by positivity) (hf _) hk3 hx
  have h1 := absorb_log hc (show 1 ≤ (K:ℝ) by linarith) hδ herr
  linarith [hm δ hδ]

end
end RulerInterval
#print axioms RulerInterval.uniform_rate
