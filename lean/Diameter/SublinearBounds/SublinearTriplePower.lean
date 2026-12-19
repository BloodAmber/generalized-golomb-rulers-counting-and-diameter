import Diameter.SublinearBounds.SublinearTripleSlots

noncomputable section
namespace Sublinear.Settings
open Finset Real
variable (s : Settings) {u y : ℕ}

def D (i : ℕ) := ((s.K:ℝ)/i)^s.δ

lemma D_one {i : ℕ} (hi : i ∈ Icc 1 s.K) : 1 ≤ s.D i := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hi
  exact one_le_rpow ((one_le_div (by positivity : 0 < (i:ℝ))).mpr
    (by exact_mod_cast hr)) s.lower

lemma weight_upper (i j : s.Letter) (h : s.K < i.val+j.val) :
    s.J i j ≤ (1+81/1000000)*s.D i.val*s.D j.val := by
  have hb (x : s.Letter) : bump s.K s.δ x.val ≤ s.D x.val-1 := by
    unfold bump
    split
    · exact le_rfl
    · exact sub_nonneg.mpr (s.D_one (s.index x))
  have hu := (density_bounds s.lower (by linarith [s.upperBound])
    (by norm_num : (0:ℝ) ≤ 1/100000) (s.index i) (s.index j) h).2
  have hx := s.D_one (s.index i)
  have hy := s.D_one (s.index j)
  unfold J weight
  nlinarith [s.upperBound,hb i,hb j,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

theorem triple_point {w : Fin 3 → s.Letter} (hw : w ∈ s.middle u y) :
    s.tripleWeight w ≤ (1+18/100000)*
      (s.D (w 0).val * (s.D y)^2 * s.D (w 2).val) / y := by
  obtain ⟨he,_,h1,h2⟩ := s.triple_spec hw
  subst y
  have hy : 0 < ((w 1).val:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (s.index _)).1
  have hh : (1-1/100000:ℝ)*(w 1).val ≤ s.H (w 1) :=
    (retained_bounds s.lower s.upperBound s.cut (s.index _)).1
  have h := mul_le_mul (s.weight_upper (w 0) (w 1) h1)
    (s.weight_upper (w 1) (w 2) (by omega)) (s.J_nonneg _ _)
    ((s.J_nonneg _ _).trans (s.weight_upper _ _ h1))
  have hn : 0 ≤ s.D (w 0).val * (s.D (w 1).val)^2 * s.D (w 2).val := by
    unfold D; positivity
  unfold tripleWeight
  rw [div_le_div_iff₀ (s.H_pos _) hy]
  linarith [mul_le_mul_of_nonneg_right h hy.le, mul_le_mul_of_nonneg_left hh hn,
    mul_nonneg hn hy.le]

def excess (y i : ℕ) := (s.D y)^2*(s.D i)^2-1

theorem end_excess (u : ℕ) (hy : y ∈ Icc 1 s.K) {a : Fin 3} (ha : a=0 ∨ a=2) :
    ∑ w ∈ s.middle u y, s.excess y (w a).val ≤ ∑ i ∈ Icc 1 y, s.excess y i := by
  let f := fun w : Fin 3 → s.Letter => (w a).val+y-s.K
  have hm (w) (hw : w ∈ s.middle u y) : f w ∈ Icc 1 y ∧ f w ≤ (w a).val := by
    have ht := s.triple_spec hw
    have hi := mem_Icc.mp (s.index (w a))
    have hj := mem_Icc.mp hy
    unfold f
    simp only [mem_Icc]
    rcases ha with rfl|rfl <;> omega
  calc
    _ ≤ ∑ i ∈ (s.middle u y).image f, s.excess y i := by
      rw [sum_image (s.end_inj u y ha)]
      apply sum_le_sum
      intro w hw
      have hx := hm w hw
      have hf := (mem_Icc.mp hx.1).1
      have hd : s.D (w a).val ≤ s.D (f w) :=
        rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hx.2)) s.lower
      unfold excess
      exact sub_le_sub (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by unfold D; positivity) hd 2) (sq_nonneg _)) le_rfl
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
        exact (hm w hw).1
      · intro i hi _
        have h := mem_Icc.mp hi
        have h' := mem_Icc.mp hy
        exact sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ (s.D_one hy)) (one_le_pow₀ (s.D_one (i:=i) (mem_Icc.mpr (by omega)))))

end Sublinear.Settings
#print axioms Sublinear.Settings.end_excess
#print axioms Sublinear.Settings.triple_point
