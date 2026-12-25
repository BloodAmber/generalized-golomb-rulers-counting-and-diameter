import Counting.Complements.SignedGrouped

namespace SignedCover
open Matrix Finset
variable {R : Type} [CommRing R] {n : ℕ}
abbrev Square (R : Type) (n : ℕ) := Matrix (Fin n) (Fin n) R

def valueOf (b : Bool) (A : Square R n) : R :=
  if b then A.det else A.permanent

def phase (b : Bool) : R := if b then -1 else 1

def minor (A : Square R (n+1)) (i j : Fin (n+1)) := A.submatrix i.succAbove j.succAbove

lemma choose_row (b : Bool) (A : Square R (n+1)) (i : Fin (n+1)) (s : Finset (Fin (n+1))) :
    valueOf b A = valueOf b (defer A i s) +
      ∑ j ∈ s, phase b ^ (i.val+j.val) * A i j * valueOf b (minor A i j) := by
  cases b
  · simpa [valueOf,phase,minor] using plain_step A i s
  · exact row_step A i s

def waitCol (A : Square R (n+1)) (i : Fin (n+1)) (s : Finset (Fin (n+1))) :=
  (defer A.transpose i s).transpose

lemma choose_col (b : Bool) (A : Square R (n+1)) (j : Fin (n+1)) (s : Finset (Fin (n+1))) :
    valueOf b A = valueOf b (waitCol A j s) +
      ∑ i ∈ s, phase b ^ (j.val+i.val) * A i j * valueOf b (minor A i j) := by
  have ht {k : ℕ} (M : Square R k) : valueOf b M.transpose = valueOf b M := by
    cases b <;> simp [valueOf]
  simpa only [waitCol,minor,ht,transpose_apply,← transpose_submatrix] using
    choose_row b A.transpose j s

/-- The incoming index drops by one after matching the outgoing port.
This is the extra minus sign for a simultaneous signed double match. -/
lemma after_match (b : Bool) (A : Square R (n+2)) (r : Fin (n+1))
    (s : Finset (Fin (n+1))) (hs : ∀ i ∈ s, i ≤ r) {j : Fin (n+1)} (hj : j ∈ s) :
    let B := minor A r.succ j.castSucc
    valueOf b B = valueOf b (waitCol B r s) +
      ∑ i ∈ s, (phase b ^ (r.succ.val+i.val) * phase b) * A i.castSucc r.succ *
        valueOf b (minor B i r) := by
  dsimp only
  rw [choose_col b _ r s]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have he : (phase b : R) ^ (r.succ.val+i.val) * phase b = phase b ^ (r.val+i.val) := by
    rw [Fin.val_succ,show r.val+1+i.val = r.val+i.val+1 by omega,pow_succ,mul_assoc]
    cases b <;> simp [phase]
  rw [he]
  simp only [minor,submatrix_apply,Fin.succAbove_succ_of_le _ _ (hs i hi),
    Fin.succAbove_castSucc_of_le _ _ (hs j hj)]

theorem two_ports (b : Bool) (A : Square R (n+2)) (r : Fin (n+1))
    (s : Finset (Fin (n+1))) (hs : ∀ i ∈ s, i ≤ r) :
    let S := s.image Fin.castSucc
    let D := defer A r.succ S
    valueOf b A = (valueOf b (waitCol D r.succ S) +
      ∑ i ∈ S, phase b ^ (r.succ.val+i.val) * A i r.succ *
        valueOf b (minor D i r.succ)) +
      ∑ j ∈ s, phase b ^ (r.succ.val+j.val) * A r.succ j.castSucc *
        (let B := minor A r.succ j.castSucc
         valueOf b (waitCol B r s) +
          ∑ i ∈ s, (phase b ^ (r.succ.val+i.val) * phase b) * A i.castSucc r.succ *
            valueOf b (minor B i r)) := by
  dsimp only
  rw [choose_row b A r.succ (s.image Fin.castSucc),choose_col b (defer A _ _) r.succ (s.image Fin.castSucc)]
  congr 1
  · congr 1
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    have hn : k.castSucc ≠ r.succ := by
      have h : k.val ≤ r.val := hs k hk
      exact Fin.ne_of_val_ne (show k.val ≠ r.val + 1 by omega)
    simp [defer,hn]
  · rw [sum_image (fun _ _ _ _ e => Fin.castSucc_injective _ e)]
    refine sum_congr rfl fun j hj => ?_
    rw [after_match b A r s hs hj]
    rfl

end SignedCover
#print axioms SignedCover.two_ports
