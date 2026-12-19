import Probability.Concentration.IntervalBet
namespace RulerInterval
open Finset Real RulerMixing
noncomputable section

abbrev Observable := List ℕ → ℝ

def predict (K : ℕ) (f : Observable) (g : List ℕ) :=
  forecastRow K (g.head?.getD K) (fun x => f (x::g))

def cumulative (f : Observable) : List ℕ → ℝ
  | [] => 0
  | x::g => f (x::g) + cumulative f g

def horizon (K : ℕ) (f : Observable) : ℕ → Observable
  | 0 => f
  | r+1 => predict K (horizon K f r)

def potential (K : ℕ) (f : Observable) : ℕ → Observable
  | 0 => fun _ => 0
  | r+1 => fun g => f g + predict K (potential K f r) g

lemma predict_linear (K : ℕ) (f g : Observable) (a b : ℝ) (l : List ℕ) :
    predict K (fun p => a*f p+b*g p) l = a*predict K f l+b*predict K g l := by
  simp only [predict,forecastRow,mul_add,sum_add_distrib,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

lemma potential_eq (K : ℕ) (f : Observable) (r : ℕ) (g : List ℕ) :
    potential K f r g - predict K (potential K f r) g = f g - horizon K f r g := by
  induction r generalizing g with
  | zero => simp [potential,predict,forecastRow,horizon]
  | succ r ih =>
    have he : potential K f (r+1) = fun g => 1*potential K f r g+1*horizon K f r g := by
      funext p
      rw [potential]
      dsimp only
      linarith [ih p]
    rw [he,predict_linear,horizon]
    dsimp only
    linarith [ih g]

lemma predict_bound (K : ℕ) {f : Observable} {C : ℝ} (hf : ∀ g, |f g| ≤ C) (g : List ℕ) :
    |predict K f g| ≤ C := by
  let y := clip K (g.head?.getD K)
  unfold predict forecastRow
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans _ (show ∑ z, refTrans K y z*C ≤ C by
    rw [← sum_mul,(isProb_refTrans K y).sum_eq_one,one_mul])
  apply sum_le_sum
  intro z _
  have hn := (isProb_refTrans K y).nonneg z
  rw [abs_mul,abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (hf _) hn

lemma potential_bound (K : ℕ) {f : Observable} (hf : ∀ g, |f g| ≤ 1)
    (r : ℕ) (g : List ℕ) : |potential K f r g| ≤ r := by
  induction r generalizing g with
  | zero => simp [potential]
  | succ r ih =>
    rw [potential,Nat.cast_succ,add_comm (r:ℝ)]
    exact (abs_add_le _ _).trans (add_le_add (hf g) (predict_bound K ih g))

def strategy (K r : ℕ) (f : Observable) (g : List ℕ) (x : ℕ) :=
  potential K f r (x::g) / r

lemma strategy_bound (K : ℕ) {r : ℕ} (hr : 0 < r)
    {f : Observable} (hf : ∀ g, |f g| ≤ 1) (g : List ℕ) (x : ℕ) :
    |strategy K r f g x| ≤ 1 := by
  have hp : 0 < (r:ℝ) := by positivity
  rw [strategy,abs_div,abs_of_pos hp,div_le_one hp]
  exact potential_bound K hf _ _

lemma strategy_eq (K : ℕ) {r : ℕ} (hr : 0 < r) (f : Observable) (g : List ℕ) :
    (r:ℝ)*innovation K (strategy K r f) g =
      cumulative f g - cumulative (horizon K f r) g +
      predict K (potential K f r) g - predict K (potential K f r) [] := by
  have hp : 0 < (r:ℝ) := by positivity
  induction g with
  | nil => simp [innovation,cumulative]
  | cons x g ih =>
    have he : forecastRow K (g.head?.getD K) (strategy K r f g) =
        predict K (potential K f r) g / r := by
      simp only [predict,forecastRow,strategy,Finset.sum_div,mul_div_assoc]
    rw [innovation,he,cumulative,cumulative,mul_add,mul_sub,strategy,
      mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne',ih]
    linarith [potential_eq K f r (x::g)]

lemma cumulative_upper {f : Observable} {b : ℝ} (hf : ∀ l, f l ≤ b) (g : List ℕ) :
    cumulative f g ≤ g.length*b := by
  induction g with
  | nil => simp [cumulative]
  | cons x g ih =>
    rw [cumulative,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [hf (x::g)]

lemma strategy_gain (K : ℕ) {r : ℕ} (hr : 0 < r)
    {f : Observable} (hf : ∀ g, |f g| ≤ 1) {b : ℝ}
    (hu : ∀ l, horizon K f r l ≤ b) (g : List ℕ) :
    cumulative f g - g.length*b - 2*r ≤ r*innovation K (strategy K r f) g := by
  rw [strategy_eq K hr]
  have h := predict_bound K (potential_bound K hf r)
  linarith [(abs_le.mp (h g)).1,(abs_le.mp (h [])).2,cumulative_upper hu g]

end
end RulerInterval
#print axioms RulerInterval.potential_eq
#print axioms RulerInterval.strategy_gain
