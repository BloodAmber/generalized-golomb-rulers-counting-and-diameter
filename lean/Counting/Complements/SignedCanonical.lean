import Counting.Complements.SignedResidual
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Fin

namespace SignedCover.Future
open Equiv Equiv.Perm Matrix Finset
variable {D F R : Type} [LinearOrder D] [Fintype F] [DecidableEq F] [CommRing R] {n : ℕ}

def types (x : Fin n → D) := univ.image x

lemma size {x : Fin n → D} (hx : Function.Injective x) : (types x).card = n := by
  rw [types,card_image_of_injective _ hx,card_univ,Fintype.card_fin]

lemma ranks {x : Fin n → D} (hx : Function.Injective x) :
    ∃ p : Perm (Fin n), x = (types x).orderEmbOfFin (size hx) ∘ p := by
  let g : Fin n → types x := fun i => ⟨x i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun i j h => hx (congrArg Subtype.val h),?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact ⟨i,rfl⟩
  refine ⟨(Equiv.ofBijective g hg).trans ((types x).orderIsoOfFin (size hx)).symm.toEquiv,?_⟩
  funext i
  exact congrArg Subtype.val
    (((types x).orderIsoOfFin (size hx)).apply_symm_apply (g i)).symm

def inversions (x : Fin n → D) : ℕ :=
  ∑ j, ((Iio j).filter (fun i => x j < x i)).card

lemma parity (p : Perm (Fin n)) (a : Fin n ↪o D) :
    p.sign = (-1 : ℤˣ) ^ inversions (a ∘ p) := by
  rw [sign_eq_prod_prod_Iio,inversions,← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun j _ => ?_
  rw [← prod_const,prod_filter]
  refine prod_congr rfl fun i hi => ?_
  have h := p.injective.ne (mem_Iio.mp hi).ne
  simp only [Function.comp_apply,OrderEmbedding.lt_iff_lt]
  rcases lt_or_gt_of_ne h with h|h
  · simp [h,not_lt.mpr h.le]
  · simp [h,not_lt.mpr h.le]

lemma sign_lift (p : Perm (Fin n)) :
    Equiv.Perm.sign (liftOld (F:=F) p) = p.sign := by
  simp [liftOld,sign_sumCongr]

omit [LinearOrder D] in
lemma clash (K : Future D F R) (x y : Fin n → D)
    (h : ¬ Function.Injective x ∨ ¬ Function.Injective y) :
    (K.residual x y).det = 0 := by
  rcases h with h|h
  · obtain ⟨i,j,he,hn⟩ := Function.not_injective_iff.mp h
    apply det_zero_of_row_eq (show (Sum.inl i : Fin n ⊕ F) ≠ .inl j by simpa)
    ext k
    cases k <;> simp [residual,he]
  · obtain ⟨i,j,he,hn⟩ := Function.not_injective_iff.mp h
    apply det_zero_of_column_eq (show (Sum.inl i : Fin n ⊕ F) ≠ .inl j by simpa)
    intro k
    cases k <;> simp [residual,he]

lemma sorted_det (K : Future D F R) {x y : Fin n → D}
    (hx : Function.Injective x) (hy : Function.Injective y) :
    (K.residual x y).det = (-1 : R) ^ (inversions x + inversions y) *
      (K.residual ((types x).orderEmbOfFin (size hx))
        ((types y).orderEmbOfFin (size hy))).det := by
  obtain ⟨p,hp⟩ := ranks hx
  obtain ⟨q,hq⟩ := ranks hy
  have h := SignedCover.reorder
    (K.residual ((types x).orderEmbOfFin (size hx))
      ((types y).orderEmbOfFin (size hy))) (liftOld p) (liftOld q)
  rw [← reroute,← hp,← hq,sign_lift,sign_lift,parity p ((types x).orderEmbOfFin (size hx)),
    parity q ((types y).orderEmbOfFin (size hy)),← hp,← hq] at h
  simpa [pow_add,mul_assoc,Units.val_pow_eq_pow_val] using h

end SignedCover.Future
#print axioms SignedCover.Future.clash
#print axioms SignedCover.Future.sorted_det
