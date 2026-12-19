import Diameter.SmallExponent.CellChord
noncomputable section
namespace RulerGrid
open Real
variable {p r : ℝ} {h H W : ℕ}

def moment (p r : ℝ) (k : ℕ) := (1-p/2)+p/2*r^k

lemma moment_one (hp : 0 < p) (hr : 1 ≤ r) (k : ℕ) : 1 ≤ moment p r k := by
  unfold moment
  linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=k) hr) hp.le]

theorem blend (hp : 0 < p) (hp' : p ≤ 1) (hr : 1 ≤ r) (hr' : r ≤ 2)
    (hh : 0 < h) (he : (H:ℝ) = r*h) {u v : Finset ℕ → ℝ}
    (hu : profile W h u) (hv : profile W H v) :
    ∃ w, feasible W p 1 w ∧ (h:ℝ)^(p+1)*moment p r 2-1 ≤ mass W w ∧
      cost W w*W = (h:ℝ)^(p+1)*h*moment p r 3 := by
  let b := (h:ℝ)^p/h
  let w := fun P => b*((1-p/2)*u P+p/2*v P)
  have hb : 0 < b := by unfold b; positivity
  have hc : 0 ≤ 1-p/2 := by linarith
  have ht (F : Finset ℕ → ℝ) :
      total W w F = b*((1-p/2)*total W u F+p/2*total W v F) := by
    simp only [total,w,mul_assoc,add_mul,Finset.mul_sum,Finset.sum_add_distrib]
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  refine ⟨w,⟨fun P hP => mul_nonneg hb.le (add_nonneg
    (mul_nonneg hc (hu.1 P hP)) (mul_nonneg (by positivity) (hv.1 P hP))),?_⟩,?_,?_⟩
  · intro d hd
    rw [ht,one_mul]
    apply (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hu.2.2.2 d hd) hc)
      (mul_le_mul_of_nonneg_left (hv.2.2.2 d hd) (by positivity))) hb.le).trans
    rw [he]
    exact chord_scaled hp hp' hr hr' (by positivity) (by positivity)
  · rw [mass,ht]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hu.2.1 hc)
      (mul_le_mul_of_nonneg_left hv.2.1 (by positivity))) hb.le)
    rw [he,rpow_add_one (by positivity)]
    have hb' : b ≤ 1 := (div_le_one (by positivity)).mpr
      (rpow_le_self_of_one_le (by exact_mod_cast hh) hp')
    have he' : b*h = (h:ℝ)^p := div_mul_cancel₀ _ (by positivity)
    rw [← he']
    unfold moment
    linarith
  · rw [cost,ht,mul_assoc,add_mul,mul_assoc,mul_assoc (p/2)]
    rw [show total W u (fun _ => 1)*W = (h:ℝ)^3 from hu.2.2.1,
      show total W v (fun _ => 1)*W = (H:ℝ)^3 from hv.2.2.1,he,rpow_add_one (by positivity)]
    unfold b moment
    field_simp
    <;> ring

end RulerGrid
#print axioms RulerGrid.blend
