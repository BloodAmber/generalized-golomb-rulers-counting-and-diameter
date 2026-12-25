import Counting.Complements.SignedPermanent
import Counting.Complements.SignedStep

namespace SignedCover
open Finset Matrix Equiv
variable {R : Type} [CommRing R] {n : ℕ}
local notation "I" => Fin (n+1)

theorem plain_step (A : Matrix I I R) (i : I) (old : Finset I) :
    A.permanent = (defer A i old).permanent +
      ∑ j ∈ old, A i j * (A.submatrix i.succAbove j.succAbove).permanent := by
  have hm (j : I) : (defer A i old).submatrix i.succAbove j.succAbove =
      A.submatrix i.succAbove j.succAbove := by
    ext a b
    simp [defer, Fin.succAbove_ne]
  rw [permanent_row A i,permanent_row (defer A i old) i,
    show old = univ.filter (fun j => j ∈ old) from by ext; simp, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [show univ.filter (fun j => j ∈ old) = old from by ext; simp, hm]
  by_cases hj : j ∈ old <;> simp [defer,hj]

def plainTerm (A : Matrix I I R) (i j : I) :=
  A i j * (A.submatrix i.succAbove j.succAbove).permanent

lemma force (A : Matrix I I R) (i j : I) :
    plainTerm A i j = (defer A i (univ.erase j)).permanent := by
  rw [permanent_row _ i,sum_eq_single j]
  · have hm : (defer A i (univ.erase j)).submatrix i.succAbove j.succAbove =
        A.submatrix i.succAbove j.succAbove := by
      ext a b
      simp [defer, Fin.succAbove_ne]
    rw [hm]
    simp [plainTerm,defer]
  · intro k _ h
    simp [defer,h]
  · simp

lemma term_eq (A : Matrix I I R) (i j k : I) (he : ∀ a, A a j = A a k) :
    plainTerm A i j = plainTerm A i k := by
  have h (a b : I) : A a (swap j k b) = A a b := by
    by_cases hj : b = j
    · simp [hj,he]
    by_cases hk : b = k
    · simp [hk,he]
    rw [swap_apply_of_ne_of_ne hj hk]
  have e : (defer A i (univ.erase j)).submatrix id (swap j k) =
      defer A i (univ.erase k) := by
    ext a b
    have hi : swap j k b = j ↔ b = k := by
      simpa only [swap_apply_right] using (show swap j k b = swap j k k ↔ b = k from (swap j k).injective.eq_iff)
    simp [defer,h,hi]
  rw [force,force,← e,permanent_permute_rows]

variable {D : Type} [DecidableEq D]
open scoped Classical in
theorem grouped_step (A : Matrix I I R) (i : I) (old : Finset I)
    (d : I → D) (he : ∀ j ∈ old, ∀ k ∈ old, d j = d k → ∀ a, A a j = A a k) :
    ∃ g : D → R, (∀ j ∈ old, g (d j) = plainTerm A i j) ∧
    A.permanent = (defer A i old).permanent +
      ∑ x ∈ old.image d, ((old.filter (fun j => d j = x)).card : R) * g x := by
  let g := fun x => if h : ∃ j ∈ old, d j = x then plainTerm A i h.choose else 0
  have hg (j : I) (hj : j ∈ old) : g (d j) = plainTerm A i j := by
    have h : ∃ k ∈ old, d k = d j := ⟨j,hj,rfl⟩
    rw [show g (d j) = _ from dif_pos h]
    exact term_eq A i _ _ (he _ h.choose_spec.1 _ hj h.choose_spec.2)
  refine ⟨g,hg,?_⟩
  rw [plain_step]
  congr 1
  change (∑ j ∈ old, plainTerm A i j) = _
  rw [← sum_fiberwise_of_maps_to (g:=d) (t:=old.image d)
    (fun j hj => mem_image_of_mem d hj)]
  refine sum_congr rfl fun x _ => ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨ha,rfl⟩ := mem_filter.mp hj
  exact (hg j ha).symm

end SignedCover
#print axioms SignedCover.grouped_step
