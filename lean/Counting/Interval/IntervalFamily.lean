import Probability.Concentration.IntervalBet
import Counting.Interval.GapLimit
import Counting.Optimal.ReverseMinima
namespace RulerInterval
open Classical Greedy Marks Finset Real
noncomputable section
variable {K n : ℕ} {δ t : ℝ} {F : List ℕ → ℕ → ℝ} {f : ℕ → ℕ}

def revWord (A : Finset ℕ) := (code A).2.reverse

lemma word_length (A : Finset ℕ) : (revWord A).length = gaps A := by
  rw [revWord,List.length_reverse]
  rcases A.eq_empty_or_nonempty with rfl|h
  · simp [code,gaps]
  · have he := congrArg List.length (code_spec h).2
    rw [length_points,sorted,Finset.length_sort] at he
    unfold gaps
    omega

lemma word_valid {A : Finset ℕ} (ha : A ∈ sets n f) (hne : A.Nonempty) :
    (code A).1 ∈ range n ∧ (∀ x ∈ revWord A, 1 ≤ x) ∧
      (revWord A).sum ≤ n ∧ ∀ d, (segSums (revWord A)).count d ≤ f d := by
  obtain ⟨hp,he⟩ := code_spec hne
  have hs : A ⊆ range n ∧ ∀ d, (differences (sorted A)).count d ≤ f d := by
    simpa [sets] using ha
  have hm (x) (hx : x ∈ points (code A).1 (code A).2) : x ∈ range n :=
    hs.1 ((Finset.mem_sort (r := (· ≤ ·))).mp (he ▸ hx : x ∈ sorted A))
  have hh := mem_range.mp (hm _ (List.mem_of_getLast? (last_point _ _)))
  refine ⟨hm _ (by simp [points]),fun x hx => hp x (List.mem_reverse.mp hx),?_,?_⟩
  · rw [revWord,List.sum_reverse]; omega
  · intro d
    rw [revWord,reversed_counts,← distances (code A).1 (code A).2,he]
    exact hs.2 d

theorem family_count (h : Ready K δ) (hs : 3 ≤ δ^2*K)
    (hf : ∀ g x, |F g x| ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/4)
    (S : Finset (Finset ℕ)) (sub : S ⊆ sets n f) (hne : ∀ A ∈ S, A.Nonempty)
    {a : ℝ} (bad : ∀ A ∈ S, a ≤ t*innovation K F (revWord A) - gaps A*(8*t^2+2*δ)) :
    (S.card:ℝ) ≤ n*((n:ℝ)+1)*K * exp (cost (rate K δ) (price K δ) K n f - a) := by
  let W := S.image revWord
  have hv (A) (ha : A ∈ S) := word_valid (sub ha) (hne A ha)
  have hcard : S.card ≤ n*W.card := by
    let key := fun A => ((code A).1,revWord A)
    have hi : Set.InjOn key S := by
      intro A hA B hB he
      have h1 := congrArg Prod.fst he
      change (code A).1 = (code B).1 at h1
      have h2 : (code A).2 = (code B).2 := List.reverse_injective (congrArg Prod.snd he)
      have hh := (code_spec (hne A hA)).2
      rw [h1,h2,(code_spec (hne B hB)).2] at hh
      simpa [sorted] using (congrArg List.toFinset hh.symm)
    have hsub : S.image key ⊆ range n ×ˢ W := by
      intro p hp
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hp
      exact mem_product.mpr ⟨(hv A ha).1,mem_image_of_mem _ ha⟩
    simpa [card_image_of_injOn hi] using card_le_card hsub
  have hlen : ∀ g ∈ W, g.length ∈ range (n+1) := by
    intro g hg
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hg
    have hle : A.card ≤ n := by
      simpa using card_le_card (mem_powerset.mp (mem_filter.mp (sub ha)).1)
    rw [word_length,mem_range,gaps]
    omega
  let U := fun m => W.filter (fun g => g.length = m)
  let E := exp (cost (rate K δ) (price K δ) K n f - a)
  have hb (m : ℕ) (_ : m ∈ range (n+1)) : ((U m).card:ℝ) ≤ K*E := by
    have hh (g) (hg : g ∈ (U m).toList) := mem_filter.mp (mem_toList.mp hg : g ∈ U m)
    rw [← length_toList]
    apply innovation_count h hs hf ht ht' f _ (U m).nodup_toList m (fun g hg => (hh g hg).2)
    all_goals
      intro g hg
      obtain ⟨A,ha,rfl⟩ := mem_image.mp (hh g hg).1
    · exact (hv A ha).2.1
    · exact (hv A ha).2.2.1
    · exact (hv A ha).2.2.2
    · rw [← (hh _ hg).2,word_length]
      exact bad A ha
  have hh := sum_le_sum hb
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_succ] at hh
  have hw : (W.card:ℝ) ≤ ((n:ℝ)+1)*(K*E) := by
    rw [card_eq_sum_card_fiberwise (f:=List.length) hlen,Nat.cast_sum]
    exact hh
  apply le_trans (Nat.cast_le.mpr hcard)
  rw [Nat.cast_mul,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)

end
end RulerInterval
#print axioms RulerInterval.family_count
