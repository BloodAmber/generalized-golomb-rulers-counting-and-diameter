import Probability.Markov.RoundedPrefix
import Probability.Windows.TripleSupport

noncomputable section
namespace RulerInterval
open Real Filter Finset Rounding
variable {n : ℕ}

def firstThree (w : Fin (n+3) → ℕ) : Fin 3 → ℕ :=
  ![w 0, Fin.tail w 0, Fin.tail (Fin.tail w) 0]

lemma rounded_three (K n : ℕ) (u : (Fin 3 → ℕ) → ℝ) :
    roundedMean K (fun w : Fin (n+3) → ℕ => u (firstThree w)) = roundedMean K u := by
  unfold roundedMean
  rw [split_words,split_words (n:=2)]
  refine sum_congr rfl fun i _ => ?_
  rw [split_words,split_words (n:=1)]
  refine sum_congr rfl fun j _ => ?_
  rw [split_words,split_words (n:=0)]
  refine sum_congr rfl fun k _ => ?_
  conv_rhs => rw [Fintype.sum_unique]
  have h (w : Fin n → Fin (K+1)) :
      firstThree (fun t : Fin (n+3) => ((Fin.cons i (Fin.cons j (Fin.cons k w)) : Fin (n+3) → Fin (K+1)) t).val+1) =
      fun a : Fin 3 => (![i,j,k] a).val+1 := by
    funext a
    fin_cases a <;> rfl
  simp only [h,target,← sum_mul,triple_prefix]
  rfl

lemma sees_long (A : Finset ℕ) (n : ℕ) :
    windowTest (fun w : Fin (n+3) → ℕ => hitTest (tripleSupport A) (firstThree w)) A = 1 := by
  rw [windowTest]
  split
  · have h : firstThree (0 : Fin (n+3) → ℕ) = 0 := by funext i; fin_cases i <;> rfl
    simp [h,hitTest,tripleSupport]
  next hl =>
    rw [empiricalRaw_eq (by omega) (by rw [word_len]; omega),word_len]
    have h (i) (hi : i ∈ range (gaps A-(n+3)+1)) :
        hitTest (tripleSupport A) (firstThree (fun j : Fin (n+3) =>
          (code A).2[i+j.val]?.getD 0)) = 1 := by
      have := mem_range.mp hi
      apply if_pos
      apply mem_insert_of_mem
      refine mem_image.mpr ⟨i,mem_range.mpr (by omega),?_⟩
      funext a
      fin_cases a <;> rfl
    rw [sum_congr rfl h,sum_const,card_range,nsmul_eq_mul,mul_one,div_self (by positivity)]

theorem long_separation {c ε : ℝ} {f : ℕ → ℕ}
    (hc : 0 < c) (hu : LinearUpper f c) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ A ∈ sets n f, ∀ r : ℕ, 3 ≤ r →
      ∃ S : Set (Fin r → ℕ),
        windowTest (S.indicator (fun _ => 1)) A = 1 ∧
        roundedMean (layer c n) (S.indicator (fun _ => 1)) < ε := by
  filter_upwards [triple_target hc hu he] with n ha A hA r hr
  let S := tripleSupport A
  have h2 := ha A hA
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hr
  let E : Set (Fin (l+3) → ℕ) := {w | firstThree w ∈ S}
  have hid : E.indicator (fun _ => (1:ℝ)) = fun w => hitTest S (firstThree w) := by
    funext w
    simp [Set.indicator,E,hitTest]
  refine ⟨E,?_⟩
  rw [hid]
  exact ⟨sees_long A l,(rounded_three _ l (hitTest S)).trans_lt h2⟩

end RulerInterval
#print axioms RulerInterval.long_separation
