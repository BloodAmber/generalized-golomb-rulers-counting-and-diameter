import Probability.Windows.FullEvent
import Probability.Pairs.PairProbability
import Probability.Windows.LongSupport
noncomputable section
namespace RulerInterval
open Finset Classical Rounding RulerWindowTV
variable {r K : ℕ}

def testSet (S : Set (Fin r → ℕ)) := S.indicator (fun _ => (1:ℝ))

def eventGap (K : ℕ) (A : Finset ℕ) (S : Set (Fin r → ℕ)) :=
  roundedMean K (testSet S)-windowTest (testSet S) A

def fullTV (K r : ℕ) (A : Finset ℕ) :=
  ⨆ S : Set (Fin r → ℕ), |eventGap K A S|

lemma test_range (S : Set (Fin r → ℕ)) (w : Fin r → ℕ) :
    0 ≤ testSet S w ∧ testSet S w ≤ 1 := by
  by_cases h : w ∈ S <;> simp [testSet,h]

lemma test_compl (S : Set (Fin r → ℕ)) (w : Fin r → ℕ) :
    testSet Sᶜ w = 1-testSet S w := by
  by_cases h : w ∈ S <;> simp [testSet,h]

lemma event_id (hr : 1 ≤ r) (A : Finset ℕ) (S : Set (Fin r → ℕ)) :
    0 ≤ windowTest (testSet S) A ∧
    windowTest (testSet Sᶜ) A = 1-windowTest (testSet S) A := by
  unfold windowTest
  split
  · exact ⟨(test_range S _).1,test_compl S _⟩
  next h =>
    have hg : r ≤ (code A).2.length := by rw [word_len]; omega
    rw [empiricalRaw_eq hr hg,empiricalRaw_eq hr hg]
    constructor
    · exact div_nonneg (sum_nonneg fun _ _ => (test_range S _).1) (by positivity)
    simp_rw [test_compl,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,sub_div,
      div_self (by positivity : (((code A).2.length-r+1:ℕ):ℝ) ≠ 0)]

lemma ref_id (hr : 1 ≤ r) (K : ℕ) (S : Set (Fin r → ℕ)) :
    0 ≤ roundedMean K (testSet S) ∧
    roundedMean K (testSet Sᶜ) = 1-roundedMean K (testSet S) := by
  have hp : IsProb (target K r) := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hr
    exact rounded_prob K l
  unfold roundedMean
  constructor
  · exact sum_nonneg fun w _ => mul_nonneg (hp.nonneg w) (test_range S _).1
  simp_rw [test_compl,mul_sub,mul_one,sum_sub_distrib,hp.sum_eq_one]

lemma gap_compl (hr : 1 ≤ r) (K : ℕ) (A : Finset ℕ) (S : Set (Fin r → ℕ)) :
    eventGap K A Sᶜ = -eventGap K A S := by
  rw [eventGap,eventGap,(ref_id hr _ _).2,(event_id hr _ _).2]
  ring

lemma gap_bound (hr : 1 ≤ r) (K : ℕ) (A : Finset ℕ) (S : Set (Fin r → ℕ)) :
    |eventGap K A S| ≤ 1 := by
  have h (U : Set (Fin r → ℕ)) : eventGap K A U ≤ 1 := by
    unfold eventGap
    linarith [(ref_id hr K Uᶜ).1,(ref_id hr K U).2,(event_id hr A U).1]
  rw [abs_le]
  exact ⟨by linarith [h Sᶜ,gap_compl hr K A S],h S⟩

lemma event_le_tv (hr : 1 ≤ r) (K : ℕ) (A : Finset ℕ) (S : Set (Fin r → ℕ)) :
    |eventGap K A S| ≤ fullTV K r A :=
  le_ciSup (show BddAbove (Set.range (fun U : Set (Fin r → ℕ) => |eventGap K A U|))
    from ⟨1,by rintro _ ⟨U,rfl⟩; exact gap_bound hr K A U⟩) S

lemma tv_unit (hr : 1 ≤ r) (K : ℕ) (A : Finset ℕ) :
    0 ≤ fullTV K r A ∧ fullTV K r A ≤ 1 :=
  ⟨(abs_nonneg _).trans (event_le_tv hr K A ∅),ciSup_le (gap_bound hr K A)⟩

end RulerInterval
#print axioms RulerInterval.tv_unit
