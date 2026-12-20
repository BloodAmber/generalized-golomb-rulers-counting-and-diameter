import Counting.Interval.MarkTiltTree
import Counting.Interval.IntervalFamily

noncomputable section
namespace RulerInterval.MarkTilt
open Finset Real Soft
variable {a t : ℝ} {n x y K : ℕ}

open Greedy Marks Classical

lemma family (ha' : 0 < a) (t : ℝ) (f : ℕ → ℕ)
    (S : Finset (Finset ℕ)) (sub : S ⊆ sets n f) (hne : ∀ A ∈ S, A.Nonempty)
    {u : ℝ} (bad : ∀ A ∈ S, u ≤ t*gaps A) :
    (S.card:ℝ) ≤ n*((n:ℝ)+1)*Soft.height a n (2*n) *
      exp (cost (4*a) (fee a t n) (2*n) n f - u) := by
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
  let E := exp (cost (4*a) (fee a t n) (2*n) n f - u)
  have hb (m : ℕ) (_ : m ∈ range (n+1)) : ((U m).card:ℝ) ≤ Soft.height a n (2*n)*E := by
    have hh (g) (hg : g ∈ (U m).toList) := mem_filter.mp (mem_toList.mp hg : g ∈ U m)
    rw [← length_toList]
    apply fixed ha' t f _ (U m).nodup_toList m (fun g hg => (hh g hg).2)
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
  have hw : (W.card:ℝ) ≤ ((n:ℝ)+1)*(Soft.height a n (2*n)*E) := by
    rw [card_eq_sum_card_fiberwise (f:=List.length) hlen,Nat.cast_sum]
    exact hh
  apply le_trans (Nat.cast_le.mpr hcard)
  rw [Nat.cast_mul,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)


theorem all (ha : 0 < a) (t : ℝ) (f : ℕ → ℕ)
    (S : Finset (Finset ℕ)) (sub : S ⊆ sets n f)
    {u : ℝ} (bad : ∀ A ∈ S, u ≤ t*gaps A) :
    (S.card:ℝ) ≤ ((n:ℝ)+1)^3 * exp (cost (4*a) (fee a t n) (2*n) n f - u) := by
  let G := S.filter Finset.Nonempty
  have h := family ha t f G (fun _ hx => sub (mem_filter.mp hx).1)
    (fun _ hx => (mem_filter.mp hx).2) (fun A hx => bad A (mem_filter.mp hx).1)
  rw [Soft.height,if_neg (by simp only [mem_Icc]; omega)] at h
  have hs : S ⊆ insert ∅ G := by
    intro A hx
    rcases A.eq_empty_or_nonempty with h|h
    · simp [h]
    exact mem_insert_of_mem (mem_filter.mpr ⟨hx,h⟩)
  have ht : (S.card:ℝ) ≤ G.card+1 := by exact_mod_cast (card_le_card hs).trans (card_insert_le _ _)
  let E := exp (cost (4*a) (fee a t n) (2*n) n f - u)
  have he : (S.card:ℝ) ≤ G.card+E := by
    by_cases hem : ∅ ∈ S
    · have hu : u ≤ 0 := by simpa [gaps] using bad ∅ hem
      have hc : 0 ≤ cost (4*a) (fee a t n) (2*n) n f := add_nonneg (by positivity)
        (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (nn ha t n i))
      exact ht.trans (add_le_add_left (one_le_exp (sub_nonneg.mpr (hu.trans hc))) _)
    · have hg : S ⊆ G := by
        intro A hx
        exact mem_filter.mpr ⟨hx,nonempty_iff_ne_empty.mpr (by rintro rfl; contradiction)⟩
      exact le_add_of_le_of_nonneg (Nat.cast_le.mpr (card_le_card hg)) (exp_pos _).le
  linarith only [h,he,show 0 ≤ (n:ℝ)*E by unfold E; positivity,
    show 0 ≤ (n:ℝ)^2*E by unfold E; positivity]

end RulerInterval.MarkTilt
#print axioms RulerInterval.MarkTilt.all
