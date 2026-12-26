import Counting.Complements.SteinPrefix
namespace ComplementPairs.Stage.Threshold
open Polynomial Adjacency Finset Greedy Real RulerInterval.Pairs
noncomputable section


def test (h : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum (fun n => LinearMap.mulRight ℝ (h n))

lemma form (h : ℕ → ℝ) (q : ℝ[X]) :
    test h q = ∑ i ∈ q.support, q.coeff i * h i := rfl

lemma mono_test (h : ℕ → ℝ) (n : ℕ) (r : ℝ) :
    test h (monomial n r) = r*h n := by
  change (monomial n r).sum (fun i x => x*h i) = _
  rw [sum_monomial_index _ _ (by simp)]

lemma scale_test (h : ℕ → ℝ) (r : ℝ) (q : ℝ[X]) :
    test h (C r*q) = r*test h q := by
  rw [← smul_eq_C_mul,map_smul,smul_eq_mul]

lemma shift_test (h : ℕ → ℝ) (q : ℝ[X]) :
    test h (X*q) = test (fun i => h (i+1)) q := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [mul_add,map_add,ha,hb,map_add]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial,mul_left_comm,← pow_succ',
      C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,mono_test,mono_test]

lemma cons_test (h : ℕ → ℝ) (p : ℝ) (P : Multiset ℝ) :
    test h (pg (p ::ₘ P)) = (1-p)*test h (pg P) + p*test (fun i => h (i+1)) (pg P) := by
  rw [cons_pg,add_mul,map_add,scale_test,mul_assoc,scale_test,shift_test]

lemma one_test (h : ℕ → ℝ) : test h 1 = h 0 := by
  simpa using mono_test h 0 1

lemma const_test (r : ℝ) (P : Multiset ℝ) :
    test (fun _ => r) (pg P) = r := by
  induction P using Multiset.induction_on with
  | empty => rw [show pg 0 = 1 by simp [pg],one_test]
  | @cons p P ih => rw [cons_test,ih]; ring

lemma test_bound {P : Multiset ℝ} (hp : probs P) (h : ℕ → ℝ) (c : ℝ)
    (he : ∀ n, |h n| ≤ c) : |test h (pg P)| ≤ c := by
  apply le_trans _ (const_test c P).le
  rw [form,form]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg (pg_nn hp i)]
  exact mul_le_mul_of_nonneg_left (he i) (pg_nn hp i)

def op (m : ℝ) (f : ℕ → ℝ) (n : ℕ) := m*f (n+1)-n*f n

lemma op_insert (p : ℝ) (P : Multiset ℝ) (f : ℕ → ℝ) :
    test (op (p ::ₘ P).sum f) (pg (p ::ₘ P)) =
      (1-p)*test (op P.sum f) (pg P) +
      p*test (op P.sum (fun i => f (i+1))) (pg P) +
      p^2*test (fun i => f (i+2)-f (i+1)) (pg P) := by
  rw [cons_test,Multiset.sum_cons]
  simp only [form,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [op,Nat.cast_add,Nat.cast_one]
  ring

lemma op_bound {P : Multiset ℝ} (hp : probs P) {c : ℝ} (f : ℕ → ℝ)
    (hf : ∀ n, |f (n+1)-f n| ≤ c) :
    |test (op P.sum f) (pg P)| ≤ squares P*c := by
  induction P using Multiset.induction_on generalizing f with
  | empty =>
    rw [show pg 0 = 1 by simp [pg],one_test]
    simp [op,squares]
  | @cons p P ih =>
    obtain ⟨hl,hu⟩ := hp p (by simp)
    have hq : probs P := fun q hq => hp q (by simp [hq])
    rw [op_insert,show squares (p ::ₘ P) = p^2+squares P by simp [squares]]
    apply (abs_add_le _ _).trans
    apply le_trans (add_le_add (abs_add_le _ _) le_rfl)
    simp only [abs_mul,abs_of_nonneg hl,abs_of_nonneg (sub_nonneg.mpr hu),
      abs_of_nonneg (sq_nonneg p)]
    have h1 := mul_le_mul_of_nonneg_left (ih hq f hf) (sub_nonneg.mpr hu)
    have h2 := mul_le_mul_of_nonneg_left (ih hq (fun i => f (i+1)) (fun i => hf (i+1))) hl
    have h3 := mul_le_mul_of_nonneg_left
      (test_bound hq (fun i => f (i+2)-f (i+1)) c (fun i => hf (i+1))) (sq_nonneg p)
    linarith

theorem stein {P : Multiset ℝ} (hp : probs P) (hm : 0 < P.sum)
    {h : ℕ → ℝ} {a : ℝ} (hh : ∀ j, 0 ≤ h j ∧ h j ≤ 1)
    (ha : HasSum (fun k => h k * poisson P.sum k) a) :
    |test h (pg P) - a| ≤ squares P*(2/P.sum) := by
  have hl : 0 ≤ a := ha.nonneg (fun i => mul_nonneg (hh i).1 (pois_pos hm i).le)
  have hu : a ≤ 1 := hasSum_le (fun i => mul_le_of_le_one_left (pois_pos hm i).le (hh i).2)
    ha (poisson_sum _)
  let g := fun i => h i - a
  have hg (i) : |g i| ≤ 1 := abs_le.mpr ⟨by unfold g; linarith [(hh i).1],
    by unfold g; linarith [(hh i).2]⟩
  have hs : HasSum (fun k => g k * poisson P.sum k) 0 := by
    simpa [g,sub_mul] using ha.sub ((poisson_sum P.sum).mul_left a)
  have he : op P.sum (solution P.sum g) = g := funext (stein_eq hm g)
  have ht : test h (pg P) - a = test g (pg P) := by
    calc
      _ = test h (pg P) - test (fun _ => a) (pg P) := by rw [const_test]
      _ = _ := by simp [form,g,mul_sub,sum_sub_distrib]
  rw [ht,← he]
  exact op_bound hp _ (solution_diff hm hg hs)

end
end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.stein
