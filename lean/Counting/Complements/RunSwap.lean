import Counting.Complements.RunPoly

namespace ComplementPairs.Stage
open Polynomial Finset
noncomputable section

abbrev DoublePoly := Polynomial (Polynomial ℝ)
def transposed (p q : DoublePoly) := ∀ i j : ℕ, (p.coeff i).coeff j = (q.coeff j).coeff i

lemma transposed.mul {p q a b : DoublePoly} (h : transposed p q) (g : transposed a b) :
    transposed (p*a) (q*b) := by
  intro i j
  rw [coeff_mul,coeff_mul q,finset_sum_coeff,finset_sum_coeff]
  unfold transposed at h g
  simp only [coeff_mul,h,g]
  rw [sum_comm]

lemma transposed.pow {p q : DoublePoly} (h : transposed p q) (n : ℕ) :
    transposed (p^n) (q^n) := by
  induction n with
  | zero =>
    intro i j
    cases i <;> cases j <;> simp [coeff_one]
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

def crossPoly (a b c : ℝ) : DoublePoly :=
  C (1 + C a * X) + C (C b + C c * X) * X

lemma cross_swap (a b c : ℝ) : transposed (crossPoly a b c) (crossPoly b a c) := by
  intro i j
  match i,j with
  | 0,0 | 0,1 | 1,0 | 1,1 | 0,k+2 | 1,k+2 | k+2,0 | k+2,1 | k+2,l+2 =>
    simp [crossPoly,coeff_one,coeff_add,coeff_mul_X]

lemma linear_swap (u : ℝ) :
    transposed (C (1 + C u * X)) (1 + C (C u) * X) := by
  intro i j
  cases i <;> cases j <;> simp [coeff_add,coeff_mul_X,coeff_C,coeff_one,apply_ite (fun p : Polynomial ℝ => p.coeff _)] <;> split_ifs <;> simp [coeff_C]

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.cross_swap
#print axioms ComplementPairs.Stage.transposed.mul
