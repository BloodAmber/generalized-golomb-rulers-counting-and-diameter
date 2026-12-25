import Counting.Complements.StageDistance
import Counting.Complements.StageOrder

namespace ComplementPairs.Stage
open Adjacency Greedy

def triples (d : ℕ) : List ℕ → ℕ
  | a :: b :: c :: l => (if a + b + c = d then 1 else 0) + triples d (b :: c :: l)
  | _ => 0

def doubles (d : ℕ) : List ℕ → ℕ
  | a :: b :: l => (if a + b = d then 1 else 0) + doubles d (b :: l)
  | _ => 0

private lemma prefixSums_ge_head {e : ℕ} {l : List ℕ} :
    ∀ s ∈ prefixSums (e :: l), e ≤ s := by
  intro s hs
  simp only [prefixSums, List.mem_cons, List.mem_map] at hs
  rcases hs with rfl | ⟨t, _, rfl⟩ <;> omega

theorem short_band {T d : ℕ} (hd : d < 2 * T) {w : List ℕ} (hp : ∀ x ∈ w, 0 < x) (ha : AdjOk T w) :
    (segSums w).count d = w.count d + doubles d w + triples d w := by
  match w with
  | [] =>
    simp [segSums, doubles, triples]
  | [a] =>
    simp [segSums, prefixSums, doubles, triples]
  | [a, b] =>
    simp only [segSums, prefixSums, doubles, triples, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.count_cons, List.count_nil, beq_iff_eq]
    omega
  | a :: b :: c :: rest =>
    have htail_pos : ∀ x ∈ b :: c :: rest, 0 < x := fun x hx => hp x (by simp [hx])
    obtain ⟨hab, htail_adj⟩ := ha
    have ih := short_band hd htail_pos htail_adj
    have htail_zero :
        ((((prefixSums rest).map (c + ·)).map (b + ·)).map (a + ·)).count d = 0 := by
      cases rest with
      | nil => simp [prefixSums]
      | cons e rest' =>
        obtain ⟨_, hce, _⟩ := htail_adj
        rw [List.count_eq_zero]
        intro hmem
        simp only [List.mem_map] at hmem
        rcases hmem with ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, hsum⟩
        have hs_ge : e ≤ s := prefixSums_ge_head s hs
        omega
    have hseg :
        (segSums (a :: b :: c :: rest)).count d =
          (if a = d then 1 else 0) + (if a + b = d then 1 else 0) +
            (if a + b + c = d then 1 else 0) + (segSums (b :: c :: rest)).count d := by
      simp only [segSums, prefixSums, List.map_cons, List.cons_append, List.count_cons,
        List.count_append, htail_zero, beq_iff_eq]
      have h1 : (a + (b + c) = d) ↔ (a + b + c = d) := by omega
      simp only [h1]
      omega
    have hcount :
        (a :: b :: c :: rest).count d = (if a = d then 1 else 0) + (b :: c :: rest).count d := by
      simp only [List.count_cons, beq_iff_eq]
      omega
    have hdoubles :
        doubles d (a :: b :: c :: rest) =
          (if a + b = d then 1 else 0) + doubles d (b :: c :: rest) := rfl
    have htriples :
        triples d (a :: b :: c :: rest) =
          (if a + b + c = d then 1 else 0) + triples d (b :: c :: rest) := rfl
    rw [hseg, ih, hcount, hdoubles, htriples]
    omega

end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.short_band
