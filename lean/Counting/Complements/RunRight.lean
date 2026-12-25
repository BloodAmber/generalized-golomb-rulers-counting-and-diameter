import Counting.Complements.RunSwap
import Counting.Complements.RunBinom

namespace ComplementPairs.Stage
open Polynomial Finset
noncomputable section

def hyper (a b k : ℕ) (u : ℝ) := ((1+X)^a * (1+C u*X)^b).coeff k

def kernelPoly (R m : ℕ) (u v : ℝ) :=
  crossPoly 1 1 v ^ R * crossPoly 1 u (u*v) ^ m

theorem kernel_coeff (R m n : ℕ) (u v : ℝ) :
    (kernelPoly R m u v).coeff n =
      C (hyper R m n u) * ((1+X)^(R+m-n) * (1+C v*X)^n) := by
  unfold kernelPoly crossPoly hyper
  rw [coeff_mul,coeff_mul,map_sum,sum_mul]
  apply sum_congr rfl
  rintro ⟨r,k⟩ h
  have he : r+k=n := mem_antidiagonal.mp h
  subst n
  dsimp only
  have h1 (j : ℕ) : ((1+X : Polynomial ℝ)^R).coeff j = (R.choose j:ℝ) := by
    simpa using binom_linear (1:ℝ) 1 R j
  have h2 (j : ℕ) : ((1+C u * X)^m).coeff j = (m.choose j:ℝ)*u^j := by
    simpa using binom_linear (1:ℝ) u m j
  rw [binom_linear,binom_linear,h1,h2]
  by_cases hr : R < r
  · simp [Nat.choose_eq_zero_of_lt hr]
  by_cases hk : m < k
  · simp [Nat.choose_eq_zero_of_lt hk]
  rw [show R+m-(r+k)=R-r+(m-k) by omega]
  simp only [map_one,one_mul,map_mul,map_natCast,map_pow,pow_add]
  rw [show C u + C u * C v * X = C u * (1 + C v * X) by ring,mul_pow]
  ring

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.kernel_coeff
