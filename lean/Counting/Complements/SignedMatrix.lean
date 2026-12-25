import Counting.Complements.SignedColor
import Counting.Complements.SignedContinue
import Counting.Complements.SignedRoot

namespace SignedCover
open Equiv Equiv.Perm Finset Matrix
variable {α R : Type} [Fintype α] [DecidableEq α] [CommRing R]

def term (M : Matrix α α R) (p : Perm α) := ∏ i, M (p i) i

open scoped Classical in
theorem color_blocks (M : Matrix α α R) (S : Finset α) :
    (∑ p : Perm α, term M p * (colorWeight p S : R)) =
    (-1 : R)^S.card * (M.submatrix (Subtype.val : ↥S → α) Subtype.val).det *
    (M.submatrix (Subtype.val : {x // x ∉ S} → α) Subtype.val).permanent := by
  classical
  let P := fun x => x ∈ S
  let join := subtypeCongrHom P
  have stable (a : Perm ↥S) (b : Perm {x // x ∉ S}) : Stable (a.subtypeCongr b) S := by
    intro x
    by_cases hx : x ∈ S
    · rw [subtypeCongr.left_apply _ _ hx]
      exact iff_of_true hx (a ⟨x,hx⟩).property
    · rw [subtypeCongr.right_apply _ _ hx]
      exact iff_of_false hx (b ⟨x,hx⟩).property
  have e : (∑ p : Perm α, term M p * (colorWeight p S : R)) =
      ∑ u : Perm ↥S × Perm {x // x ∉ S}, term M (join u) * (colorWeight (join u) S : R) := by
    refine Eq.trans (sum_subset (filter_subset (fun p => Stable p S) univ) ?_).symm ?_
    · intro p hp hn
      have h : ¬Stable p S := fun h => hn (mem_filter.mpr ⟨hp,h⟩)
      simp [colorWeight,h]
    symm
    refine sum_bij (fun u _ => join u) (fun u _ => mem_filter.mpr
      ⟨mem_univ _,stable u.1 u.2⟩) (fun _ _ _ _ he => subtypeCongrHom_injective P he) ?_ (by intros; rfl)
    intro p hp
    have h := (mem_filter.mp hp).2
    refine ⟨(p.subtypePerm (p := P) h,p.subtypePerm (p := fun x => ¬P x)
      (fun x => not_congr (h x))),mem_univ _,?_⟩
    ext x
    simp only [join,subtypeCongrHom_apply]
    by_cases hx : P x
    · rw [subtypeCongr.left_apply _ _ hx]; rfl
    · rw [subtypeCongr.right_apply _ _ hx]; rfl
  rw [e,Fintype.sum_prod_type,det_apply',mul_sum,sum_mul,permanent]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have eq : (a.subtypeCongr b).subtypePerm (p := P) (stable a b) = a := by
    ext x
    exact subtypeCongr.left_apply_subtype a b x
  unfold join term colorWeight
  rw [subtypeCongrHom_apply, dif_pos (stable a b),part,sign_ofSubtype,eq,
    ← Fintype.prod_subtype_mul_prod_subtype P]
  simp only [subtypeCongr.left_apply_subtype,subtypeCongr.right_apply_subtype,
    submatrix_apply,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  rw [mul_comm (_ * _) ((-1 : R)^_ * _), mul_assoc, mul_assoc, mul_assoc]
  rw [show Subtype.fintype (fun x => x ∈ S) = Finset.Subtype.fintype S from Subsingleton.elim _ _]

noncomputable def evaluate (b : Bool) (M : Matrix α α R) :=
  let e := (Fintype.equivFin α).symm
  run b (Fintype.card α) (Fintype.card α) (M.submatrix e e)

lemma evaluate_eq (b : Bool) (M : Matrix α α R) (hz : ∀ i, M i i = 0) :
    evaluate b M = if b then M.det else M.permanent := by
  unfold evaluate
  dsimp only
  rw [loopless _ _ (fun i => hz _)]
  cases b <;> simp [valueOf,Future.permanent_reindex,det_submatrix_equiv_self]

open scoped Classical in
theorem matrix_runs (M : Matrix α α R) (r : α) (hz : ∀ i, M i i = 0) :
    (∑ p ∈ (covers α).filter IsCycle, term M p) =
    ∑ S ∈ univ.filter (fun S : Finset α => r ∉ S),
      (-1 : R)^S.card * evaluate true (M.submatrix (Subtype.val : ↥S → α) Subtype.val) *
      evaluate false (M.submatrix (Subtype.val : {x // x ∉ S} → α) Subtype.val) := by
  classical
  have free : ∀ p ∈ covers α, ∀ x, p x ≠ x := fun _ hp => (mem_filter.mp hp).2
  rw [← weighted r _ free]
  let sets := univ.filter (fun S : Finset α => r ∉ S)
  trans ∑ p ∈ covers α, ∑ S ∈ sets, term M p * (colorWeight p S : R)
  · refine sum_congr rfl fun p hp => ?_
    rw [← colors p r (free p hp),Int.cast_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [evaluate_eq true (M.submatrix (Subtype.val : ↥S → α) Subtype.val) (fun i => hz i),
    evaluate_eq false (M.submatrix (Subtype.val : {x // x ∉ S} → α) Subtype.val) (fun i => hz i)]
  simp only [Bool.false_eq_true, if_false, if_true, ← color_blocks]
  apply sum_subset (subset_univ _)
  intro p hp hn
  simp [covers] at hn
  obtain ⟨x,hx⟩ := hn
  have he : term M p = 0 := prod_eq_zero (mem_univ x) (by rw [hx,hz])
  rw [he,zero_mul]

end SignedCover
#print axioms SignedCover.matrix_runs
