import Probability.Markov.RoundedTV

noncomputable section
namespace Rounding
open Set MeasureTheory
variable {K n m : ℕ}

lemma extend_density {T : Type} [Fintype T] (i : Fin (K+1))
    (W : T → Fin n → Fin (K+1)) (v : Fin m → Fin (K+1))
    (h : ∀ x ∈ Ioc (0:ℝ) (K+1), ∑ w, density K n (W w) x = density K m v x)
    (x : ℝ) (hx : x ∈ Ioc (0:ℝ) (K+1)) :
    ∑ w, density K (n+1) (Fin.cons i (W w)) x =
      density K (m+1) (Fin.cons i v) x := by
  simp only [density,Fin.cons_zero,Fin.tail_cons]
  rw [← integral_finset_sum _ (fun w _ => part_int (regular K n (W w)) i _ _)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y hy
  have hy' : y ∈ Ioc (0:ℝ) (K+1) := ⟨by linarith [hx.2,hy.1],hy.2⟩
  by_cases hi : y ∈ bin i
  · simp only [part,indicator_of_mem hi,← Finset.sum_div,h y hy']
  · simp [part,hi]

theorem triple_prefix (i j k : Fin (K+1)) (n : ℕ) :
    ∑ w : Fin n → Fin (K+1), rounded K (n+2)
      (Fin.cons i (Fin.cons j (Fin.cons k w))) = rounded K 2 ![i,j,k] := by
  have h0 (x : ℝ) (hx : x ∈ Ioc (0:ℝ) (K+1)) :
      ∑ w : Fin n → Fin (K+1), density K n w x = density K 0 ![] x := by
    rw [sum_density K n hx,density,max_eq_left hx.1.le]
  have h1 := extend_density k (fun w => w) ![] h0
  have h2 := extend_density j (fun w => Fin.cons k w) ![k] h1
  simp only [rounded,Fin.cons_zero,Fin.tail_cons,← Finset.mul_sum]
  rw [← integral_finset_sum _ (fun w _ =>
    first_int i (regular K (n+2) (Fin.cons j (Fin.cons k w))))]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  change (∑ w : Fin n → Fin (K+1),
    first i (density K (n+2) (Fin.cons j (Fin.cons k w))) x) =
    first i (density K 2 (Fin.cons j ![k])) x
  by_cases hi : x ∈ bin i
  · simp only [first,indicator_of_mem hi]
    exact h2 x hx
  · simp [first,hi]

end Rounding
#print axioms Rounding.triple_prefix
