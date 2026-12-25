import Counting.Complements.BandTriple
import Counting.Complements.BandFrozen

namespace ComplementPairs.Stage
open Adjacency

private lemma early_adjOk {T c : ℕ} :
    ∀ {w : List ℕ}, AdjOk T w → AdjOk T (early T c w)
  | [], _ => by simp [early, AdjOk]
  | [a], _ => by
    by_cases ha' : stage T a < c <;> simp [early, ha', AdjOk]
  | a :: b :: rest, ha => by
    have ih := early_adjOk (T := T) (c := c) ha.2
    by_cases ha' : stage T a < c
    · by_cases hb' : stage T b < c
      · have heq : early T c (a :: b :: rest) = a :: b :: early T c rest := by
          simp [early, ha', hb']
        have heqb : early T c (b :: rest) = b :: early T c rest := by
          simp [early, hb']
        rw [heq]
        exact ⟨ha.1, by rwa [heqb] at ih⟩
      · have heq : early T c (a :: b :: rest) = a :: early T c (b :: rest) := by
          simp [early, ha']
        rw [heq]
        cases htail : early T c (b :: rest) with
        | nil => simp [AdjOk]
        | cons x xs =>
          rw [htail] at ih
          refine ⟨?_, ih⟩
          have hnx : ¬ (2 * x < T) := head_early_not_low ha.2 hb' htail
          have hna : ¬ (2 * a < T) := fun hlow =>
            hb' (lt_of_le_of_lt (stage_neighbor hlow ha.1) ha')
          omega
    · have heq : early T c (a :: b :: rest) = early T c (b :: rest) := by
        simp [early, ha']
      rw [heq]
      exact ih

private lemma triple_stages {T d c x y z : ℕ}
    (hd : d < T + c) (hc : 2 * (d - T) < T)
    (hxy : x + y ≥ T) (hyz : y + z ≥ T) (hsum : x + y + z = d) :
    2 * x < T ∧ 2 * z < T ∧ stage T x < c ∧ stage T y < c ∧ stage T z < c := by
  unfold stage
  omega

theorem early_triples {T d c : ℕ} (hd : d < T + c) (hc : 2 * (d - T) < T)
    {w : List ℕ} (ha : AdjOk T w) :
    triples d (early T c w) = triples d w := by
  match w with
  | [] => simp [early, triples]
  | [a] =>
    by_cases ha' : stage T a < c <;> simp [early, ha', triples]
  | [a, b] =>
    by_cases ha' : stage T a < c <;> by_cases hb' : stage T b < c <;>
      simp [early, ha', hb', triples]
  | a :: b :: e :: rest =>
    have ih := early_triples hd hc ha.2
    have hadj_tail : AdjOk T (early T c (b :: e :: rest)) := early_adjOk ha.2
    by_cases ha' : stage T a < c
    · by_cases hb' : stage T b < c
      · by_cases he' : stage T e < c
        · have heq : early T c (a :: b :: e :: rest) = a :: b :: e :: early T c rest := by
            simp [early, ha', hb', he']
          have heqb : early T c (b :: e :: rest) = b :: e :: early T c rest := by
            simp [early, hb', he']
          rw [heq, triples, ← heqb, ih, triples]
        · have hne : a + b + e ≠ d := by
            intro hsum
            exact he' (triple_stages hd hc ha.1 ha.2.1 hsum).2.2.2.2
          have heq : early T c (a :: b :: e :: rest) = a :: b :: early T c (e :: rest) := by
            simp [early, ha', hb']
          have heqb : early T c (b :: e :: rest) = b :: early T c (e :: rest) := by
            simp [early, hb']
          rw [heq, triples, if_neg hne, zero_add]
          cases htail : early T c (e :: rest) with
          | nil =>
            rw [heqb, htail] at ih
            simpa [triples] using ih
          | cons x xs =>
            have hbx : b + x ≥ T := by
              rw [heqb, htail] at hadj_tail
              exact hadj_tail.1
            have hnex : a + b + x ≠ d := by
              intro hsum
              have hlow : 2 * x < T := (triple_stages hd hc ha.1 hbx hsum).2.1
              exact head_early_not_low ha.2.2 he' htail hlow
            rw [triples, if_neg hnex, zero_add, ← htail, ← heqb, ih]
      · have hne : a + b + e ≠ d := by
          intro hsum
          exact hb' (triple_stages hd hc ha.1 ha.2.1 hsum).2.2.2.1
        have heq : early T c (a :: b :: e :: rest) = a :: early T c (b :: e :: rest) := by
          simp [early, ha']
        rw [heq, triples, if_neg hne, zero_add]
        cases htail : early T c (b :: e :: rest) with
        | nil =>
          rw [htail] at ih
          simpa [triples] using ih
        | cons x xs =>
          cases xs with
          | nil =>
            rw [htail] at ih
            simpa [triples] using ih
          | cons y zs =>
            have hxy : x + y ≥ T := by
              rw [htail] at hadj_tail
              exact hadj_tail.1
            have hax : a + x ≥ T := by
              have hnx : ¬ (2 * x < T) := head_early_not_low ha.2 hb' htail
              have hna : ¬ (2 * a < T) := fun hlow =>
                hb' (lt_of_le_of_lt (stage_neighbor hlow ha.1) ha')
              omega
            have hnex : a + x + y ≠ d := by
              intro hsum
              have hlow : 2 * a < T := (triple_stages hd hc hax hxy hsum).1
              exact hb' (lt_of_le_of_lt (stage_neighbor hlow ha.1) ha')
            rw [triples, if_neg hnex, zero_add, ← htail, ih]
    · have hne : a + b + e ≠ d := by
        intro hsum
        exact ha' (triple_stages hd hc ha.1 ha.2.1 hsum).2.2.1
      have heq : early T c (a :: b :: e :: rest) = early T c (b :: e :: rest) := by
        simp [early, ha']
      rw [heq, triples, if_neg hne, zero_add, ih]

end ComplementPairs.Stage

#print axioms ComplementPairs.Stage.early_triples
