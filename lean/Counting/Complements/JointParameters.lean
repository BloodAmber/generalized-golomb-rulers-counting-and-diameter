import Mathlib.Tactic

namespace ComplementPairs
open Real Filter

theorem joint_parameters {a C : ℝ} (ha : 0 < a) (hc : 0 < C) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ K : ℕ in atTop, ∀ W : ℝ, 1 ≤ W →
      ∃ r : ℕ, ∃ u q s : ℝ, 25*C*W < r ∧ 0 ≤ u ∧ 0 ≤ q ∧ q ≤ 1/2 ∧ 0 < s ∧
      ∀ N B D : ℕ, a*K*W ≤ N → a*K*W ≤ B → (N:ℝ) ≤ C*K*W → (B:ℝ) ≤ C*K*W →
        (D:ℝ) ≤ C*K*K*W → (K:ℝ)/48*(a*K*W) ≤ (D:ℝ)-N →
        r ≤ N ∧ s*r ≤ u*N ∧ (D:ℝ)*u ≤ (B:ℝ)-r ∧ (B:ℝ) ≤ ((D:ℝ)-N)*q ∧
        -(E*W) ≤ r*log s - 2*q*N := by
  let L := 26*C+1
  let x := a/(2*C)
  let y := 48*C/a
  let s := min 1 (x*a/L)
  have hl : 0 < L := by unfold L; positivity
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hs : 0 < s := by unfold s; positivity
  have hlog := log_nonpos hs.le (show s ≤ 1 from min_le_left _ _)
  refine ⟨2*y*C-L*log s,by linarith [mul_nonpos_of_nonneg_of_nonpos hl.le hlog, mul_pos hy hc],?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (max (2*y) (2*L/a)))] with K hK
  change max (2*y) (2*L/a) ≤ (K:ℝ) at hK
  obtain ⟨h1,h2⟩ := max_le_iff.mp hK
  have hk : 0 < (K:ℝ) := by linarith
  intro W hw
  have hw' : 0 < W := by linarith
  let r := ⌈26*C*W⌉₊
  have hr : (r:ℝ) ≤ L*W := by
    unfold L r
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 26*C*W)]
  have hr' : (r:ℝ) ≤ a*K*W/2 := by
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp h2) hw'.le]
  refine ⟨r,x/K,y/K,s,?_,by positivity,by positivity,
    (div_le_iff₀ hk).mpr (by linarith),hs,?_⟩
  · exact lt_of_lt_of_le (by nlinarith [mul_pos hc hw'] : 25*C*W < 26*C*W) (Nat.le_ceil _)
  intro N B D hn hb hn' hb' hd hsur
  refine ⟨Nat.cast_le (α:=ℝ) |>.mp (by linarith),?_,?_,?_,?_⟩
  · calc
      _ ≤ s*(L*W) := mul_le_mul_of_nonneg_left hr hs.le
      _ ≤ x*a/L*(L*W) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = x/K*(a*K*W) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)
  · calc
      _ ≤ C*K*K*W*(x/K) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = a*K*W/2 := by unfold x; field_simp; ring
      _ ≤ _ := by linarith
  · calc
      _ ≤ C*K*W := hb'
      _ = (K:ℝ)/48*(a*K*W)*(y/K) := by unfold y; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsur (by positivity)
  · have he : y/K*N ≤ y*C*W := calc
      _ ≤ y/K*(C*K*W) := mul_le_mul_of_nonneg_left hn' (by positivity)
      _ = _ := by field_simp; ring
    rw [mul_assoc 2 (y / (K:ℝ))]
    calc
      _ = L*W*log s - 2*(y*C*W) := by ring
      _ ≤ _ := sub_le_sub (mul_le_mul_of_nonpos_right hr hlog)
        (mul_le_mul_of_nonneg_left he (by norm_num))

end ComplementPairs
#print axioms ComplementPairs.joint_parameters
