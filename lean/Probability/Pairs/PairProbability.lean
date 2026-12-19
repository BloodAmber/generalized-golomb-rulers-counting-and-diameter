import Probability.Pairs.PairWindowLimit

noncomputable section
namespace RulerInterval.Pairs
open RulerWindowTV Rounding Finset Real Filter
variable {K : ℕ} {c ε : ℝ} {f : ℕ → ℕ}

def completeMass (p : PairWord K → ℝ) : Option (PairWord K) → ℝ
  | some w => p w
  | none => 1-∑ w, p w

lemma complete_prob (p : PairWord K → ℝ) (hp : ∀ w, 0 ≤ p w) (hs : ∑ w, p w ≤ 1) :
    IsProb (completeMass p) where
  nonneg x := by
    cases x with
    | some w => exact hp w
    | none => exact sub_nonneg.mpr hs
  sum_eq_one := by
    rw [Fintype.sum_option]
    simp [completeMass]

def empirical (K : ℕ) (A : Finset ℕ) : Option (PairWord K) → ℝ :=
  completeMass (frequency (revWord A))

def reference (K : ℕ) := completeMass (target K 2)

lemma empirical_prob (K : ℕ) (A : Finset ℕ) : IsProb (empirical K A) :=
  complete_prob _ (by intro w; unfold frequency; positivity) (mass_le_one _)

lemma reference_prob (K : ℕ) : IsProb (reference K) :=
  complete_prob _ (rounded_prob K 1).nonneg (rounded_prob K 1).sum_eq_one.le

lemma pairTV_eq (K : ℕ) (A : Finset ℕ) :
    pairTV K A = tv (empirical K A) (reference K) := by
  have hp : IsProb (target K 2) := rounded_prob K 1
  rw [pairTV,deficit_eq _ hp,tv_symm,tv,Fintype.sum_option]
  simp only [reference,empirical,completeMass,hp.sum_eq_one,sub_self,zero_sub,abs_neg,
    abs_of_nonneg (sub_nonneg.mpr (mass_le_one (K:=K) (revWord A)))]
  ring

theorem critical_pair_law (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c)
    (he : 0 < ε) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ᶠ n in atTop,
      (((sets n f).filter fun A =>
        ε ≤ |tv (empirical (layer c n) A) (reference (layer c n)) -
          exp (-c)*c^⌊c⌋₊/(⌊c⌋₊.factorial:ℝ)|).card:ℝ) /
          (sets n f).card ≤ C*exp (-a*(layer c n:ℝ)^2) := by
  simpa only [pairTV_eq,poisson] using pair_tv_limit hc hl hu he

end RulerInterval.Pairs
#print axioms RulerInterval.Pairs.empirical_prob
#print axioms RulerInterval.Pairs.reference_prob
#print axioms RulerInterval.Pairs.critical_pair_law
