import Counting.Complements.SignedStep

namespace SignedCover
open Equiv Equiv.Perm Finset Matrix
variable {A B D F R : Type} [CommRing R]

/-- Old ports can only meet future vertices. Both directions are arbitrary. -/
structure Future (D F R : Type) where
  outgoing : D → F → R
  incoming : F → D → R
  rest : F → F → R

namespace Future
def residual (K : Future D F R) (x y : A → D) : Matrix (A ⊕ F) (A ⊕ F) R :=
  of fun i j => match i,j with
    | .inl _, .inl _ => 0
    | .inl a, .inr b => K.outgoing (x a) b
    | .inr a, .inl b => K.incoming a (y b)
    | .inr a, .inr b => K.rest a b

def liftOld (p : A ≃ B) : (A ⊕ F) ≃ (B ⊕ F) := sumCongr p (Equiv.refl F)

lemma reroute (K : Future D F R) (x y : B → D) (p q : A ≃ B) :
    K.residual (x ∘ p) (y ∘ q) =
      (K.residual x y).submatrix (liftOld p) (liftOld q) := by
  ext i j
  cases i <;> cases j <;> rfl

variable [Fintype A] [Fintype B] [Fintype F] [DecidableEq A] [DecidableEq B] [DecidableEq F]

def ordinary (K : Future D F R) (x y : A → D) : R :=
  ∑ p : Perm (A ⊕ F), ∏ i, K.residual x y i (p i)

theorem relabel (K : Future D F R) (x y : B → D) (p q : A ≃ B) :
    K.ordinary (x ∘ p) (y ∘ q) = K.ordinary x y := by
  unfold ordinary
  rw [reroute]
  refine Fintype.sum_equiv ((liftOld p).equivCongr (liftOld q)) _ _ fun σ => ?_
  refine Fintype.prod_equiv (liftOld p) _ _ fun i => ?_
  simp [Equiv.equivCongr]

variable [DecidableEq D]

def freq (x : A → D) (d : D) := Fintype.card {a // x a = d}

omit [DecidableEq A] [DecidableEq B] in
lemma match_freq {x : A → D} {y : B → D} (h : freq x = freq y) :
    ∃ p : A ≃ B, x = y ∘ p := by
  have he (d : D) : Nonempty ({a // x a = d} ≃ {b // y b = d}) :=
    Fintype.card_eq.mp (congrFun h d)
  let e := fun d => Classical.choice (he d)
  exact ⟨ofFiberEquiv e,funext fun a => (ofFiberEquiv_map e a).symm⟩

theorem ordinary_compress (K : Future D F R) {x y : A → D} {u v : B → D}
    (hx : freq x = freq u) (hy : freq y = freq v) :
    K.ordinary x y = K.ordinary u v := by
  obtain ⟨p,rfl⟩ := match_freq hx
  obtain ⟨q,rfl⟩ := match_freq hy
  exact K.relabel u v p q

end Future
end SignedCover
#print axioms SignedCover.Future.ordinary_compress
