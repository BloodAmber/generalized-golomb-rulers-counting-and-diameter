import Probability.Pairs.PairForecast

noncomputable section
namespace RulerInterval.Pairs
open RulerMixing Finset
variable {K : ℕ}

/-- The history is in reverse order, with the most recent gap first. -/
def starts (y : Fin (K+1)) (g : List ℕ) := g.head? = some (y.val+1)

instance (y : Fin (K+1)) (g : List ℕ) : Decidable (starts y g) := by
  unfold starts
  infer_instance

def visits (y : Fin (K+1)) (g : List ℕ) := g.tail.count (y.val+1)

def hits (y : Fin (K+1)) : List ℕ → Fin (K+1) → ℕ
  | [], _ => 0
  | x::g, z => hits y g z + if starts y g ∧ x = z.val+1 then 1 else 0

lemma visits_step (y : Fin (K+1)) (x : ℕ) (g : List ℕ) :
    visits y (x::g) = visits y g + if starts y g then 1 else 0 := by
  cases g with
  | nil => simp [visits,starts]
  | cons a g => simp [visits,starts,List.count_cons]

def value (f : ℕ → ℕ) (u : ℕ → ℝ) (y : Fin (K+1)) (g : List ℕ) :=
  rowSum y (f (y.val+1) - visits y g) u (hits y g)

def bet (f : ℕ → ℕ) (u : ℕ → ℝ) (y : Fin (K+1)) (g : List ℕ) (x : ℕ) :=
  if starts y g then gain y (f (y.val+1) - visits y g - 1) u (hits y g) x else 0

def strategy (K : ℕ) (f : ℕ → ℕ) (u : ℕ → ℝ) (g : List ℕ) (x : ℕ) :=
  ∑ y : Fin (K+1), bet f u y g x

lemma strategy_bound (K : ℕ) (f : ℕ → ℕ) {u : ℕ → ℝ}
    (hu : ∀ k, u k ∈ Set.Icc (0:ℝ) 1) (g : List ℕ) (x : ℕ) :
    |strategy K f u g x| ≤ 1 := by
  unfold strategy
  by_cases h : ∃ y : Fin (K+1), starts y g
  · obtain ⟨y,hy⟩ := h
    rw [sum_eq_single_of_mem y (mem_univ _),bet,if_pos hy]
    · exact gain_bound _ _ hu _ _
    intro z _ hz
    refine if_neg ?_
    intro h'
    exact hz (Fin.ext (Nat.add_right_cancel (Option.some.inj (h'.symm.trans hy))))
  · push_neg at h
    simp [bet,h]

lemma value_step {f : ℕ → ℕ} (u : ℕ → ℝ) (y : Fin (K+1)) (x : ℕ) (g : List ℕ)
    (h : visits y (x::g) ≤ f (y.val+1)) :
    value f u y (x::g) - value f u y g =
      bet f u y g x - forecastRow K (g.head?.getD K) (bet f u y g) := by
  rw [visits_step] at h
  unfold value bet
  rw [visits_step]
  by_cases hy : starts y g
  · rw [if_pos hy] at h
    have ht : g.head?.getD K = y.val+1 := by rw [show g.head? = _ from hy]; rfl
    simp only [hy,if_true,ht,hits,true_and]
    rw [show f (y.val+1) - visits y g = (f (y.val+1) - visits y g - 1)+1 by omega]
    simp only [Nat.add_sub_cancel]
    rw [show f (y.val+1)-(visits y g+1) = f (y.val+1)-visits y g-1 by omega]
    exact row_step _ _ _ _ _
  · simp [hy,hits,forecastRow]

theorem ledger {f : ℕ → ℕ} (u : ℕ → ℝ) (g : List ℕ)
    (h : ∀ y : Fin (K+1), visits y g ≤ f (y.val+1)) :
    (∑ y : Fin (K+1), value f u y g) - (∑ y : Fin (K+1), value f u y []) =
      innovation K (strategy K f u) g := by
  induction g with
  | nil => simp [innovation]
  | cons x g ih =>
    have hh (y : Fin (K+1)) : visits y g ≤ f (y.val+1) := by
      have ht := h y
      rw [visits_step] at ht
      omega
    have hs := sum_congr (s₁:=univ) rfl (fun y _ => value_step u y x g (h y))
    rw [sum_sub_distrib,sum_sub_distrib] at hs
    have he : (∑ y : Fin (K+1), forecastRow K (g.head?.getD K) (bet f u y g)) =
        forecastRow K (g.head?.getD K) (strategy K f u g) := by
      simp only [forecastRow,strategy,mul_sum]
      rw [sum_comm]
    rw [he] at hs
    rw [innovation,← ih hh]
    unfold strategy at *
    linarith

end RulerInterval.Pairs
#print axioms RulerInterval.Pairs.ledger
#print axioms RulerInterval.Pairs.strategy_bound
