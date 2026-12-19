import Probability.Windows.WindowSup
noncomputable section
namespace RulerInterval.Pairs
open Finset Classical Rounding
variable {K : ℕ}
abbrev Actual := Fin 2 → ℕ

def raw (w : PairWord K) : Actual := fun i => (w i).val+1

lemma raw_injective (K : ℕ) : Function.Injective (raw (K:=K)) := by
  intro w z he
  funext i
  exact Fin.ext (Nat.add_right_cancel (congrFun he i))

def inside (K : ℕ) (S : Set Actual) := S ∩ Set.range (raw (K:=K))

lemma expand_test (S : Set Actual) (v : Actual) :
    testSet (inside K S) v = ∑ w : PairWord K,
      (if v = raw w then (1:ℝ) else 0)*testSet S (raw w) := by
  by_cases hv : v ∈ Set.range (raw (K:=K))
  · obtain ⟨w,rfl⟩ := hv
    rw [sum_eq_single_of_mem w (mem_univ w)]
    · have hr : raw w ∈ Set.range (raw (K:=K)) := ⟨w,rfl⟩
      simp [testSet,inside,hr,Set.indicator]
    intro z _ hz
    have hne : raw w ≠ raw z := fun h => hz (raw_injective K h.symm)
    simp [hne]
  have hn (w : PairWord K) : v ≠ raw w := fun he => hv ⟨w,he.symm⟩
  simp [testSet,inside,hv,hn,Set.indicator]

lemma raw_pos (w : PairWord K) : (0 : Actual) ≠ raw w := by
  intro h
  have := congrFun h 0
  simp [raw] at this

lemma window_match (g : List ℕ) (i : ℕ) (w : PairWord K) :
    (fun j : Fin 2 => g[i+j.val]?.getD 0) = raw w ↔
      g[i]? = some ((w 0).val+1) ∧ g[i+1]? = some ((w 1).val+1) := by
  have he (j : ℕ) (x : ℕ) : g[j]?.getD 0 = x+1 ↔ g[j]? = some (x+1) := by
    cases g[j]? <;> simp
  constructor
  · intro h
    exact ⟨(he _ _).mp (by simpa [raw] using congrFun h 0),
      (he _ _).mp (by simpa [raw] using congrFun h 1)⟩
  rintro ⟨hx,hy⟩
  funext j
  fin_cases j
  · simpa [raw] using (he _ _).mpr hx
  · simpa [raw] using (he _ _).mpr hy

lemma inside_empirical (A : Finset ℕ) (S : Set Actual) :
    windowTest (testSet (inside K S)) A =
      ∑ w : PairWord K, frequency (revWord A) w * testSet S (raw w) := by
  unfold windowTest
  split
  next h =>
    have hl : (revWord A).length-1 = 0 := by rw [word_length]; omega
    simp [expand_test,raw_pos,frequency,hl]
  next h =>
    have hg : 2 ≤ (code A).2.length := by rw [word_len]; omega
    rw [empiricalRaw_eq (by decide) hg]
    simp_rw [expand_test]
    rw [sum_comm,sum_div]
    apply sum_congr rfl
    intro w _
    rw [frequency,revWord,hits_eq,List.length_reverse,← sum_mul,
      show (code A).2.length-2+1 = (code A).2.length-1 by omega]
    simp only [window_match,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,div_mul_eq_mul_div]

end RulerInterval.Pairs
#print axioms RulerInterval.Pairs.inside_empirical
