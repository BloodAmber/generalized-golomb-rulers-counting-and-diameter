import Counting.Optimal.ReverseMinima
import Mathlib.Data.List.Palindrome

open Greedy ExactRuler Finset Adjacency
namespace LMScale

lemma palindrome_parity {g : List ℕ} (h : g.reverse = g) :
    g.count 2 % 2 = 0 ∨ g.count 4 % 2 = 0 := by
  have hp := List.Palindrome.of_reverse_eq h
  clear h
  induction hp with
  | nil => simp
  | singleton x =>
    by_cases h2 : x = 2
    · simp [h2]
    · simp [List.count_cons, h2, Ne.symm h2]
  | cons_concat x ih =>
    simp only [List.count_cons,List.count_append,List.count_nil]
    split_ifs <;> omega

theorem no_palindrome {K t : ℕ} (hk : 3 ≤ K) {g : List ℕ}
    (hg : g ∈ good lmCap (K+1) t) : g.reverse ≠ g := by
  obtain ⟨⟨hp,hn,hs⟩,he⟩ := (mem_good _ _ _ _).mp hg
  have hc := (greedy_eq_iff_count_of_segSums _ _ _ _ hp hs hn).mp he
  intro h
  have h' := palindrome_parity h
  rw [hc,hc] at h'
  simp [greedyCount,lmCap,show 2 ≤ K+1 by omega,show 4 ≤ K+1 by omega] at h'


theorem free_count {K t : ℕ} (hk : 3 ≤ K) :
    (good lmCap (K+1) t).length = 2*(classes K t).card := by
  let S := (good lmCap (K+1) t).toFinset
  have hmap : Set.MapsTo unoriented S (classes K t) :=
    fun _ hg => mem_image_of_mem _ hg
  rw [← List.toFinset_card_of_nodup (no_duplicates lmCap (K+1) t)]
  change S.card = _
  rw [card_eq_sum_card_fiberwise hmap]
  have hsize (a) (ha : a ∈ classes K t) :
      (S.filter (fun g => unoriented g = a)).card = 2 := by
    obtain ⟨g,hg,rfl⟩ := mem_image.mp ha
    have hmem := List.mem_toFinset.mp hg
    obtain ⟨⟨hp,hn,hs⟩,he⟩ := (mem_good _ _ _ _).mp hmem
    have hr : g.reverse ∈ S := by
      apply List.mem_toFinset.mpr
      apply (mem_good _ _ _ _).mpr
      exact ⟨⟨fun d hd => hp d (List.mem_reverse.mp hd),by simpa using hn,
        fun d => (Marks.reversed_counts g d).trans_le (hs d)⟩,by simpa using he⟩
    have heq : S.filter (fun w => unoriented w = unoriented g) = unoriented g := by
      ext w
      rw [mem_filter,orientation_iff]
      simp only [unoriented,mem_insert,mem_singleton]
      exact ⟨And.right,fun hw => ⟨by rcases hw with rfl|rfl; exact hg; exact hr,hw⟩⟩
    rw [heq]
    simp [unoriented,Ne.symm (no_palindrome hk hmem)]
  rw [sum_congr rfl hsize]
  simp [mul_comm]

end LMScale
#print axioms LMScale.free_count
