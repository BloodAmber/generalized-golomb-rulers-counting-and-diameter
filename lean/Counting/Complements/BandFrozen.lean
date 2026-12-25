import Counting.Complements.StageLaw

namespace ComplementPairs.Stage
open Adjacency

def early (T c : ℕ) (w : List ℕ) := w.filter fun a => decide (stage T a < c)

lemma stage_neighbor {T a b : ℕ} (hl : 2 * a < T) (hab : a + b ≥ T) :
    stage T b ≤ stage T a := by
  unfold stage
  omega

lemma head_early_not_low {T c : ℕ} :
    ∀ {b : ℕ} {rest : List ℕ},
      AdjOk T (b :: rest) → ¬ (stage T b < c) →
      ∀ {x : ℕ} {xs : List ℕ},
        early T c (b :: rest) = x :: xs → ¬ (2 * x < T)
  | b, [], _, hb, x, xs, h => by
    simp [early, hb] at h
  | b, d :: rest, ha, hb, x, xs, h => by
    have h' : early T c (d :: rest) = x :: xs := by
      simpa [early, hb] using h
    by_cases hd : stage T d < c
    · have hdx : d = x := by
        have hcons : d :: early T c rest = x :: xs := by
          simpa [early, hd] using h'
        exact (List.cons.inj hcons).1
      intro hlow
      subst hdx
      have hle : stage T b ≤ stage T d := stage_neighbor hlow (by have := ha.1; omega)
      exact hb (lt_of_le_of_lt hle hd)
    · exact head_early_not_low ha.2 hd h'

theorem early_edges {T c u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hu' : stage T u < c) (hv' : stage T v < c) (hl : 2 * u < T ∨ 2 * v < T)
    {w : List ℕ} (ha : AdjOk T w) :
    edges u v (early T c w) = edges u v w := by
  induction w with
  | nil => simp [early, edges]
  | cons a rest ih =>
    cases rest with
    | nil =>
      by_cases ha' : stage T a < c <;> simp [early, ha', edges]
    | cons b rest' =>
      have ih' := ih ha.2
      by_cases ha' : stage T a < c
      · by_cases hb' : stage T b < c
        · have heq : early T c (a :: b :: rest') = a :: b :: early T c rest' := by
            simp [early, ha', hb']
          have heqb : early T c (b :: rest') = b :: early T c rest' := by
            simp [early, hb']
          rw [heq, edges, ← heqb, ih', edges]
        · have hne : ¬ (a = u ∧ b = v) := by
            rintro ⟨_, rfl⟩
            exact hb' hv'
          have heq : early T c (a :: b :: rest') = a :: early T c (b :: rest') := by
            simp [early, ha']
          rw [heq, edges, if_neg hne, zero_add]
          cases htail : early T c (b :: rest') with
          | nil =>
            rw [htail] at ih'
            simpa [edges] using ih'
          | cons x xs =>
            have hnex : ¬ (a = u ∧ x = v) := by
              rintro ⟨rfl, rfl⟩
              rcases hl with hlu | hlv
              · have hle : stage T b ≤ stage T a := stage_neighbor hlu ha.1
                exact hb' (lt_of_le_of_lt hle hu')
              · exact head_early_not_low ha.2 hb' htail hlv
            rw [edges, if_neg hnex, zero_add, ← htail, ih']
      · have hne : ¬ (a = u ∧ b = v) := by
          rintro ⟨rfl, _⟩
          exact ha' hu'
        have heq : early T c (a :: b :: rest') = early T c (b :: rest') := by
          simp [early, ha']
        rw [heq, edges, if_neg hne, zero_add, ih']

end ComplementPairs.Stage

#print axioms ComplementPairs.Stage.early_edges
