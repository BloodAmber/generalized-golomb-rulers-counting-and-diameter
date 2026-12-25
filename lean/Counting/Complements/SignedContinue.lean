import Counting.Complements.SignedRun
import Counting.Complements.SignedSweep

namespace SignedCover.Future
open Matrix Equiv Finset
variable {R A B D F : Type} [CommRing R] {m n : ℕ}

lemma permanent_reindex [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (M : Matrix B B R) :
    (M.submatrix e e).permanent = M.permanent := by
  unfold permanent
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ => ?_
  refine Fintype.prod_equiv e _ _ fun i => ?_
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply,submatrix_apply]

def order (n : ℕ) (e : Fin m ≃ F) : Fin (n+m) ≃ Fin n ⊕ F :=
  finSumFinEquiv.symm.trans (sumCongr (Equiv.refl _) e)

def table (K : Future D F R) (x y : Fin n → D) (e : Fin m ≃ F) :=
  (K.residual x y).submatrix (order n e) (order n e)

lemma table_ready (K : Future D F R) (x y : Fin n → D) (e : Fin m ≃ F)
    (hz : ∀ i, K.rest i i = 0) : Ready n (K.table x y e) := by
  intro i j
  refine Fin.addCases (m:=n) (n:=m) (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (m:=n) (n:=m) (fun j => ?_) (fun j => ?_) j
  · simp [table,order,residual]
  · simp [table,order,residual]; omega
  · simp [table,order,residual]; omega
  · intro h
    have he : i = j := by
      change (n+i.val < n ∧ n+j.val < n) ∨ n+i.val = n+j.val at h
      exact Fin.ext (by omega)
    subst j
    simp [table,order,residual,hz]

def continueWith (K : Future D F R) (x y : Fin n → D) (e : Fin m ≃ F) (b : Bool) : R :=
  run b m (n+m) (K.table x y e)

variable [Fintype F] [DecidableEq F]

theorem continuation (K : Future D F R) (x y : Fin n → D) (e : Fin m ≃ F)
    (hz : ∀ i, K.rest i i = 0) (b : Bool) :
    K.continueWith x y e b =
      if b then (K.residual x y).det else (K.residual x y).permanent := by
  unfold continueWith
  rw [run_eq _ _ _ _ (by omega) (by rw [Nat.add_sub_cancel]; exact K.table_ready x y e hz)]
  unfold valueOf table
  rw [det_submatrix_equiv_self,permanent_reindex]

end SignedCover.Future
#print axioms SignedCover.Future.continuation
