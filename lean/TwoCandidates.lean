import Std

/- The long-distance packing step in all three parts.
   S indexes successive partial sums. skip expresses the lower bound
   for the sum of two consecutive gaps. -/
namespace RulerLong

def candidates (S : Nat → Nat) (t d low high : Nat) :=
  (List.range (t+1)).filter (fun i =>
    decide (S i + d ≥ S t + low ∧ S i + d ≤ S t + high))

theorem at_most_two (S : Nat → Nat) (t d low high T : Nat)
    (strict : ∀ i j, i < j → j ≤ t → S i < S j)
    (skip : ∀ i, i+2 ≤ t → S i + T ≤ S (i+2))
    (narrow : high < low + T) :
    (candidates S t d low high).length ≤ 2 := by
  let L := candidates S t d low high
  have sorted : L.Pairwise (· < ·) := by
    unfold L candidates
    exact List.Pairwise.filter _ List.pairwise_lt_range
  have valid : ∀ i ∈ L, i ≤ t ∧ S t + low ≤ S i + d ∧ S i + d ≤ S t + high := by
    intro i hi
    simp [L, candidates] at hi
    omega
  change L.length ≤ 2
  generalize L = xs at *
  match xs with
  | [] | [_] | [_, _] => simp
  | i :: j :: k :: rest =>
    have hi := valid i (by simp)
    have hk := valid k (by simp)
    simp only [List.pairwise_cons, List.forall_mem_cons] at sorted
    have h1 : i + 2 ≤ k := by omega
    have h2 := skip i (by omega)
    have h3 : S (i+2) ≤ S k := by
      by_cases e : i+2 = k
      · simp [e]
      · exact Nat.le_of_lt (strict (i+2) k (by omega) hk.1)
    omega

#print axioms at_most_two
end RulerLong
