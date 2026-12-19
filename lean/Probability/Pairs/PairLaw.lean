import Probability.Pairs.PairLimit

noncomputable section
namespace RulerInterval.Pairs
open Real Filter Finset RulerMixing Topology

def poisson (c : ℝ) (j : ℕ) := exp (-c) * c^j / j.factorial

lemma poisson_pgf (c s : ℝ) :
    HasSum (fun j => poisson c j * s^j) (exp (-c*(1-s))) := by
  have hh : HasSum (fun j : ℕ => (c*s)^j / (j.factorial:ℝ)) (exp (c*s)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ (c*s)
  rw [show -c*(1-s) = -c+c*s by ring,exp_add]
  apply (hh.mul_left (exp (-c))).congr_fun
  intro j
  unfold poisson
  rw [mul_pow]
  ring

lemma poisson_sum (c : ℝ) : HasSum (poisson c) 1 := by
  simpa using poisson_pgf c 1

def atom (j k : ℕ) : ℝ := if k = j then 1 else 0

def histogram (K : ℕ) (g : List ℕ) (j : ℕ) :=
  observed K (atom j) g / (refTotalDeg K:ℝ)

lemma hist_nonneg (K : ℕ) (g : List ℕ) (j : ℕ) : 0 ≤ histogram K g j := by
  unfold histogram observed
  refine div_nonneg (sum_nonneg fun y _ => sum_nonneg fun z _ => ?_) (by positivity)
  unfold atom
  split <;> norm_num

lemma hist_pgf (K : ℕ) (g : List ℕ) (s : ℝ) :
    HasSum (fun j => histogram K g j * s^j)
      (observed K (fun j => s^j) g / (refTotalDeg K:ℝ)) := by
  have h (y z : Fin (K+1)) :
      HasSum (fun j => atom j (hits y g z)*s^j) (s^(hits y g z)) := by
    apply (hasSum_ite_eq (hits y g z) (s^(hits y g z))).congr_fun
    intro j
    by_cases hj : j = hits y g z
    · subst j; simp [atom]
    · simp [atom,hj,Ne.symm hj]
  have hh (y : Fin (K+1)) := hasSum_sum (s:=refNeighbors K y) (fun z _ => h y z)
  have ht := hasSum_sum (s:=univ) (fun y _ => hh y)
  apply (ht.div_const (refTotalDeg K:ℝ)).congr_fun
  intro j
  simp [histogram,observed,div_mul_eq_mul_div,sum_mul]

lemma hist_sum (K : ℕ) (g : List ℕ) : HasSum (histogram K g) 1 := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (refTotalDeg_pos K)
  have h : observed K (fun _ => 1) g = (refTotalDeg K:ℝ) := by
    simp [observed,refTotalDeg,refDeg]
  simpa [h,hp.ne'] using hist_pgf K g 1

end RulerInterval.Pairs
#print axioms RulerInterval.Pairs.hist_sum
#print axioms RulerInterval.Pairs.poisson_pgf
