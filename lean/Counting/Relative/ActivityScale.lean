import Counting.Relative.LengthTail

noncomputable section
namespace RulerInterval.Activity
open Greedy Finset Real Relative Filter
open scoped Classical
variable {K n j : ℕ}

def center (K : ℕ) := (K:ℝ)^2/2
def keep (K j : ℕ) := |(j:ℝ) - center K| ≤ horizon K
abbrev family (n : ℕ) := sets n lmCap
abbrev relaxed (K n : ℕ) := sets n (capTo n (horizon K))
def band (K : ℕ) (S : Finset (Finset ℕ)) := S.filter fun A => keep K A.card

structure Bounds (K n : ℕ) : Prop where
  big : 30 ≤ K
  logs : 12000000 ≤ log K
  count : 0 < ((family n).card:ℝ)
  poly : (n:ℝ)+1 ≤ exp (4*loss K)
  sub : family n ⊆ relaxed K n
  extra : ((relaxed K n \ family n).card:ℝ) ≤ (family n).card * exp (-(240*loss K))
  high : ∀ A ∈ family n, (A.card:ℝ) ≤ center K + horizon K
  tail : ∀ j : ℕ, ((smallSets n lmCap j).card:ℝ) ≤ (family n).card *
    exp (124*loss K - log K/4*(center K - j))

theorem ready : ∀ᶠ n : ℕ in atTop, Bounds (layer 1 n) n := by
  filter_upwards [LengthTilt.length_tail,lower_precision one_pos lower_linear,
    (layer_limit one_pos).eventually (eventually_ge_atTop 30),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (layer_limit one_pos))).eventually (eventually_ge_atTop 12000000)] with n ht h hk hl
  let K := layer 1 n
  change 30 ≤ K at hk
  change 12000000 ≤ log K at hl
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  have hp : 0 < log K := by linarith
  have hK : 0 < (K:ℝ) := by linarith
  have hsize : (n:ℝ)+1 ≤ width K := by
    have he : (n:ℝ) ≤ 1*((K:ℝ)+1)^3/3 := (layer_bracket one_pos n).2
    unfold width
    nlinarith
  have hn : (n:ℝ) ≤ width K := by linarith
  have hlow : mainTerm 1 K ≤ log (sets n lmCap).card + loss K := by
    have hh := h (1/log K) (by change 1 ≤ 1/log K*(log K+1)
                               rw [div_mul_eq_mul_div,one_mul,one_le_div hp]; linarith)
    change mainTerm 1 K ≤ log (sets n lmCap).card + 1*(1/log K)*(K:ℝ)^2 at hh
    rw [show 1*(1/log K)*(K:ℝ)^2 = loss K by unfold loss; ring] at hh
    exact hh
  have ha : 0 < ((family n).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨∅,by simp [family,sets,Marks.sorted,Marks.differences]⟩)
  obtain ⟨hd,hw,_⟩ := horizon_bounds hk hl
  have hs : family n ⊆ relaxed K n := (cut_sandwich (by change 1 ≤ K; omega) hd).1
  have hb := (loss_bounds hk hl).1
  refine ⟨hk,hl,ha,?_,hs,?_,?_,?_⟩
  · simpa using poly_bound hk hl (n:=n+1) (by push_cast; exact hsize.trans (width_le hk))
  · change ((relaxed K n \ family n).card:ℝ) ≤ _
    rw [card_sdiff hs,Nat.cast_sub (card_le_card hs)]
    unfold relaxed
    rw [interval_transfer]
    apply (total_tail hk hl hn).trans
    rw [← exp_log ha,← exp_add,exp_le_exp]
    unfold family
    linarith [(loss_bounds hk hl).2.1]
  · intro A hA
    apply (cut_size (by change 1 ≤ K; omega) hd (hs hA)).trans
    change (K:ℝ)^2/2 + 4*K ≤ (K:ℝ)^2/2 + horizon K
    apply add_le_add le_rfl
    apply le_of_mul_le_mul_right _ hp
    linarith [mul_pos hK hp]
  · intro j
    apply (ht j).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [exp_le_exp]
    change 123*loss K - log K/K/4*(LengthTilt.capacity K n - (K:ℝ)*j) ≤ _
    have hu : (K:ℝ)*(center K - K) ≤ LengthTilt.capacity K n := by
      rw [LengthTilt.capacity_eq,center]
      have hh : 1*(K:ℝ)^3/3 ≤ (n:ℝ) := (layer_bracket one_pos n).1
      nlinarith
    have hv := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ log K / K)
    rw [← mul_assoc,div_mul_cancel₀ _ hK.ne'] at hv
    rw [show log K/K/4*(LengthTilt.capacity K n - (K:ℝ)*j) =
      (log K/K*LengthTilt.capacity K n - log K*j)/4 by field_simp; ring]
    linarith

end RulerInterval.Activity
#print axioms RulerInterval.Activity.ready
