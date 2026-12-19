import Counting.Relative.SpanOrbits

namespace RulerInterval.Relative
open Greedy Finset LMTransfer

lemma length_le {g : List ℕ} (hp : ∀ x ∈ g, 0 < x) : g.length ≤ g.sum := by
  induction g with
  | nil => simp
  | cons x g ih =>
    obtain ⟨hx,hg⟩ := List.forall_mem_cons.mp hp
    rw [List.length_cons,List.sum_cons]
    specialize ih hg
    omega

lemma layer_le {m S : ℕ} {g : List ℕ} (hg : g ∈ LMTransfer.layer m S) : m ≤ S := by
  obtain ⟨⟨hp,hl,_⟩,hs⟩ := mem_layer.mp hg
  rw [← hl,← hs]
  exact length_le hp

lemma too_many {m S : ℕ} (h : S < m) : N m S = 0 := by
  rw [size,card_eq_zero]
  ext g
  simp only [Finset.not_mem_empty,iff_false]
  exact fun hg => not_le.mpr h (layer_le hg)

def directed (S : ℕ) := ∑ r ∈ range (S+1), N r S
def symmetric (S : ℕ) := ∑ r ∈ range (S+1), fixed r S

lemma directed_sum {S n : ℕ} (hs : S < n) :
    ∑ r ∈ range n, N r S = directed S := by
  symm
  exact sum_subset (range_mono hs) fun r _ hr => too_many (by rw [mem_range] at hr; omega)

noncomputable def intervals (n : ℕ) := (sets n lmCap).card

lemma intervals_eq (n : ℕ) : intervals n = 1 +
    ∑ a ∈ range n, ∑ s ∈ range n, if a+s < n then directed s else 0 := by
  rw [intervals,LMTransfer.interval_count]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  simp only [← ite_sum_zero, directed_sum (mem_range.mp hs)]

lemma first_difference (n : ℕ) :
    intervals (n+1) = intervals n + ∑ s ∈ range (n+1), directed s := by
  rw [intervals_eq,intervals_eq,sum_range_succ']
  have h (a : ℕ) : (∑ s ∈ range (n+1), if a+1+s < n+1 then directed s else 0) =
      ∑ s ∈ range n, if a+s < n then directed s else 0 := by
    rw [sum_range_succ,if_neg (by omega : ¬a+1+n < n+1),add_zero]
    exact sum_congr rfl fun s _ => by simp only [show a+1+s < n+1 ↔ a+s < n by omega]
  simp_rw [h]
  rw [add_assoc]
  congr 2
  exact sum_congr rfl fun s hs => if_pos (by simpa using mem_range.mp hs)

theorem second_difference (s : ℕ) :
    intervals (s+2) + intervals s = 2*intervals (s+1) + directed (s+1) := by
  have h := first_difference (s+1)
  rw [sum_range_succ] at h
  rw [h,first_difference s]
  ring

theorem reflection_difference (s : ℕ) :
    intervals (s+2) + intervals s + symmetric (s+1) =
      2*intervals (s+1) + 2*(atSpan (s+1)).ncard := by
  rw [second_difference,add_assoc,
    (orbits_bounded (S:=s+1) (m:=s+1) (fun hg => layer_le hg)).2,exact_all,sum_add_distrib]
  rfl

end RulerInterval.Relative
#print axioms RulerInterval.Relative.second_difference
#print axioms RulerInterval.Relative.reflection_difference
