import Counting.Relative.GapEvents

noncomputable section
namespace RulerInterval.LengthTilt
open Greedy Finset Real Relative Filter
open scoped Classical
variable {K n : ℕ} {A : Finset ℕ}

/-- One exceptional family for the length and every event of the empirical gap law. -/
def atypical (n K : ℕ) :=
  (sets n lmCap).filter fun A =>
    513*(loss K/log K) < |(gaps A:ℝ) - (K:ℝ)^2/2| ∨
    ∃ D : Finset ℕ, 159/log K < |empirical A D - reference K D|

theorem gap_law : ∀ᶠ n : ℕ in atTop,
    let K := RulerInterval.layer 1 n
    ((atypical n K).card:ℝ) ≤ (sets n lmCap).card * exp (-(5*loss K)) := by
  filter_upwards [length_tail,
    (layer_limit one_pos).eventually (eventually_ge_atTop 30),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (layer_limit one_pos))).eventually (eventually_ge_atTop 12000000)] with n ht hk hl
  intro K
  change 30 ≤ K at hk
  change 12000000 ≤ log K at hl
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  have hp : 0 < log K := by linarith
  have hK : 0 < (K:ℝ) := by linarith
  let b := capacity K n/K - 512*(loss K/log K)
  have he : log K/K/4*(capacity K n - (K:ℝ)*b) = 128*loss K := by
    unfold b
    field_simp
    ring
  have hb : (K:ℝ) ≤ loss K/log K :=
    (le_div_iff₀ hp).mpr (loss_bounds hk hl).1
  have hc : (K:ℝ)^2/2 - 513*(loss K/log K) ≤ b := by
    have hu : (K:ℝ)^2/2 - K ≤ capacity K n/K := by
      rw [le_div_iff₀ hK,capacity_eq]
      have hh : 1*(K:ℝ)^3/3 ≤ (n:ℝ) := (layer_bracket one_pos n).1
      nlinarith
    unfold b
    linarith
  have hx : atypical n K ⊆ smallSets n lmCap b := by
    intro A ha
    obtain ⟨hm,hex⟩ := mem_filter.mp ha
    unfold smallSets
    apply mem_filter.mpr
    refine ⟨hm,?_⟩
    by_contra! h
    have hmax : (gaps A:ℝ) ≤ (K:ℝ)^2/2+3*K := by
      have ht' := gap_ceiling one_pos (by norm_num : (0:ℝ) ≤ 0)
        (by linarith : 1 ≤ (K:ℝ)) (layer_bracket one_pos n).2
        (fun i _ => by simp [lmCap]) hm
      simpa using ht'
    rcases hex with hbad|⟨D,hbad⟩
    · rcases lt_abs.mp hbad with h1|h2
      · linarith only [h1,hmax,hb,hK]
      · exact (not_lt_of_ge (hc.trans h.le)) (by linarith only [h2])
    have hs : log K/K/4*(capacity K n - (K:ℝ)*gaps A) ≤ 128*loss K := by
      rw [← he]
      gcongr
    have hu := unused_le hk hl hm hs
    have hq : (gaps A:ℝ) ≤ (K:ℝ)*(K-1)/2+4*loss K := by
      nlinarith [(loss_bounds hk hl).1]
    exact (not_lt_of_ge (event_bound hk hl hm hu hq D)) hbad
  apply (Nat.cast_le.mpr (card_le_card hx)).trans
  apply (ht b).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [exp_le_exp]
  change 123*loss K - log K/K/4*(capacity K n - (K:ℝ)*b) ≤ _
  linarith

end RulerInterval.LengthTilt
#check RulerInterval.LengthTilt.gap_law
#print axioms RulerInterval.LengthTilt.gap_law
