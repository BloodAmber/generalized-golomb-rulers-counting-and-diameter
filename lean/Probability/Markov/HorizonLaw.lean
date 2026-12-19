import Probability.Windows.ForecastSum
import Probability.Windows.Empirical

namespace RulerInterval
open Real Finset RulerMixing RulerWindowTV LMScale
noncomputable section
variable {K m r : ℕ}

def symbols (w : Fin m → Fin (K+1)) := List.ofFn (fun i => (w i).val+1)

lemma horizon_law (K m : ℕ) (f : Observable) (l : List ℕ) :
    horizon K f m l = ∑ w, markovRunFrom (refChain K) (clip K (l.head?.getD K)) m w *
      f ((symbols w).reverse ++ l) := by
  induction m generalizing l with
  | zero => simp [horizon,markovRunFrom,symbols]
  | succ m ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Fin (K+1))),
      Fintype.sum_prod_type,horizon,predict,forecastRow]
    apply sum_congr rfl
    intro x _
    rw [ih,mul_sum]
    apply sum_congr rfl
    intro w _
    have hh : clip K (x.val+1) = x := by
      apply Fin.ext
      simp only [clip]
      omega
    change _ = markovRunFrom _ _ _ (Fin.cons x w) * f ((symbols (Fin.cons x w)).reverse ++ l)
    have hs : symbols (Fin.cons x w) = (x.val+1)::symbols w := by
      simp [symbols,List.ofFn_succ]
    rw [hs,markovRunFrom,Fin.cons_zero,Fin.tail_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.head?_cons,Option.getD_some,hh,← mul_assoc]
    rfl

def block (r : ℕ) (f : (Fin r → ℕ) → ℝ) (l : List ℕ) :=
  if r ≤ l.length then f (fun i => l.reverse[l.length-r+i.val]?.getD 0) else 0

lemma block_bound {f : (Fin r → ℕ) → ℝ} (hf : ∀ w, |f w| ≤ 1) (l : List ℕ) :
    |block r f l| ≤ 1 := by
  unfold block
  split
  · exact hf _
  · simp

lemma block_symbols (s : ℕ) (f : (Fin r → ℕ) → ℝ) (l : List ℕ)
    (w : Fin (s+r) → Fin (K+1)) :
    block r f ((symbols w).reverse ++ l) = f (fun i => (lastR s r w i).val+1) := by
  simp only [block,List.length_append,List.length_reverse,List.reverse_append,
    List.reverse_reverse,symbols,List.length_ofFn]
  rw [if_pos (by omega)]
  congr 1
  funext i
  rw [List.getElem?_append_right (by simp;omega),List.length_reverse,
    show s+r+l.length-r+i.val-l.length = s+i.val by omega,
    List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
  rfl

open Rounding

def roundedMean (K : ℕ) (f : (Fin r → ℕ) → ℝ) :=
  ∑ w, target K r w * f (fun i => (w i).val+1)

lemma horizon_bound (K s : ℕ) {f : (Fin r → ℕ) → ℝ} (hf : ∀ w, |f w| ≤ 1)
    (l : List ℕ) :
    horizon K (block r f) (s+r) l ≤ roundedMean K f +
      2*((3/4:ℝ)^((s+1)/2) + 6*r/((K:ℝ)+1)) := by
  let x := clip K (l.head?.getD K)
  let p := markovRunFrom (refChain K) x (s+r)
  let v := fun w : Fin r → Fin (K+1) => f (fun i => (w i).val+1)
  have ht : tv (pushforward (lastR s r) p) (target K r) ≤
      (3/4:ℝ)^((s+1)/2) + 6*r/((K:ℝ)+1) :=
    (tv_triangle _ (discrete K r) _).trans (add_le_add
      (refChain_window_tv_stationary_le K x s r) (rounded_tv K r))
  have h := test_bound (pushforward (lastR s r) p) (target K r) v (fun w => hf _)
  rw [integrate_map] at h
  rw [horizon_law]
  simp only [block_symbols]
  change (∑ w, p w * v (lastR s r w)) ≤ (∑ w, target K r w*v w) + _
  linarith

end
end RulerInterval
#print axioms RulerInterval.horizon_law
#print axioms RulerInterval.block_symbols
#print axioms RulerInterval.horizon_bound
