import Counting.Relative.JointProfile

namespace RulerInterval.Relative.Joint
open Finset

def starts (A : Finset ℕ) (t : ℕ) := A.filter fun x => x+t ∈ A

lemma starts_size (A : Finset ℕ) (t : ℕ) : (starts A t).card = corr A t := by
  apply Nat.cast_injective (R := ℝ)
  have h := offset_count A t 0
  simp only [sep,Nat.sub_zero,Nat.zero_sub,add_zero,cross] at h
  rw [← h]
  simp [starts,← sum_boole,eq_comm]

lemma starts_overlap (A : Finset ℕ) (t u : ℕ) :
    (starts A t ∩ starts A u).card ≤ corr A (sep t u) := by
  rw [← starts_size]
  refine card_le_card_of_injOn (fun x => x + min t u) ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe,mem_inter,starts,mem_filter] at hx ⊢
    unfold sep
    rcases le_total t u with h|h
    · rw [min_eq_left h,show x+t+(t-u+(u-t)) = x+u by omega]
      exact ⟨hx.1.2,hx.2.2⟩
    · rw [min_eq_right h,show x+u+(t-u+(u-t)) = x+t by omega]
      exact ⟨hx.2.2,hx.1.2⟩
  · exact fun _ _ _ _ h => Nat.add_right_cancel h

theorem difference_test (A T : Finset ℕ) :
    2 * (∑ t ∈ T, corr A t) ≤ 2*A.card +
      ∑ t ∈ T, ∑ u ∈ T, if t = u then 0 else corr A (sep t u) := by
  suffices h : 2 * (∑ t ∈ T, (starts A t).card) ≤ 2*(T.biUnion (starts A)).card +
      ∑ t ∈ T, ∑ u ∈ T, if t = u then 0 else corr A (sep t u) by
    simp only [starts_size] at h
    exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_le_card
      (biUnion_subset.mpr fun t _ => filter_subset _ _))) _)
  induction T using Finset.induction_on with
  | empty => simp
  | @insert t T ht ih =>
    have h := card_union_add_card_inter (starts A t) (T.biUnion (starts A))
    have ho : (starts A t ∩ T.biUnion (starts A)).card ≤ ∑ u ∈ T, corr A (sep t u) := by
      rw [inter_biUnion]
      exact card_biUnion_le.trans (sum_le_sum fun u _ => starts_overlap A t u)
    rw [biUnion_insert,sum_insert ht,sum_insert ht,sum_insert ht,if_pos rfl]
    simp_rw [sum_insert ht, sum_add_distrib]
    have h1 : (∑ u ∈ T, if t = u then 0 else corr A (sep t u)) =
        ∑ u ∈ T, corr A (sep t u) := sum_congr rfl fun u hu =>
      if_neg (ne_of_mem_of_not_mem hu ht).symm
    have h2 : (∑ u ∈ T, if u = t then 0 else corr A (sep u t)) =
        ∑ u ∈ T, corr A (sep t u) := by
      refine sum_congr rfl fun u hu => ?_
      rw [if_neg (ne_of_mem_of_not_mem hu ht),show sep u t = sep t u by unfold sep; omega]
    rw [h1,h2]
    omega

def offDiag (A T : Finset ℕ) :=
  ∑ t ∈ T, ∑ u ∈ T, if t = u then 0 else corr A (sep t u)

def screened (F : Finset ℕ) (τ : ℕ → ℕ) (P : Finset (Finset ℕ × ℕ × ℕ))
    (Q : Finset (Finset ℕ × ℕ)) :=
  (allowed F τ P).filter fun D => ∀ q ∈ Q, 2 * (∑ t ∈ q.1, charge D τ t) ≤ q.2

variable {F : Finset ℕ} {τ : ℕ → ℕ} {P : Finset (Finset ℕ × ℕ × ℕ)}
  {Q : Finset (Finset ℕ × ℕ)} {R : Type} [CommRing R]

theorem screened_profile (X : Finset (Finset ℕ)) (w : Finset ℕ → R) (z : ℕ → R)
    (h : ∀ A ∈ X, ∀ p ∈ P, testSum p.1 0 (corr A) ≤ p.2.2)
    (k : ∀ A ∈ X, ∀ q ∈ Q, 2*A.card + offDiag A q.1 ≤ q.2) :
    (∑ A ∈ X, w A * ∏ d ∈ violations F τ A, z d) =
    ∑ D ∈ screened F τ P Q, (∑ A ∈ X with D ⊆ violations F τ A, w A) *
      ∏ d ∈ D, (z d - 1) := by
  rw [profile X w z h]
  symm
  refine sum_subset (filter_subset _ _) fun D hd hn => ?_
  have he : (X.filter fun A => D ⊆ violations F τ A) = ∅ := by
    refine eq_empty_of_forall_not_mem fun A ha => hn (mem_filter.mpr ⟨hd,?_⟩)
    obtain ⟨ha,hs⟩ := mem_filter.mp ha
    intro q hq
    refine le_trans ?_ ((difference_test A q.1).trans (k A ha q hq))
    refine Nat.mul_le_mul_left _ (sum_le_sum fun t _ => ?_)
    unfold charge
    split
    · next ht => exact (mem_filter.mp (hs ht)).2
    · exact Nat.zero_le _
  rw [he,sum_empty,zero_mul]

end RulerInterval.Relative.Joint
#print axioms RulerInterval.Relative.Joint.difference_test
#print axioms RulerInterval.Relative.Joint.screened_profile
