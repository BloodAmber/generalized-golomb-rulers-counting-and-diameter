import Counting.Relative.TiltInventory

noncomputable section
namespace RulerInterval.Relative
open Greedy Saturation Finset Real LMTransfer
variable {K t m H S : ℕ}

lemma full_subset (H m S : ℕ) : LMTransfer.layer m S ⊆ partialWords H m S := by
  intro g hg
  obtain ⟨⟨hp,hl,hv⟩,hs⟩ := mem_layer.mp hg
  exact (short_words _ _ _ _).mpr ⟨hp,hl,fun d _ => hv d,hs⟩

lemma excess_pair {g : List ℕ}
    (hg : g ∈ partialWords H m S \ LMTransfer.layer m S) :
    ∃ d ∈ range (m+1), H < (segSums g).count d := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hg
  obtain ⟨hp,hl,hh,hs⟩ := (short_words _ _ _ _).mp h
  have hn : ¬ ∀ d, (segSums g).count d ≤ lmCap d :=
    fun hv => h' (mem_layer.mpr ⟨⟨hp,hl,hv⟩,hs⟩)
  push_neg at hn
  obtain ⟨d,hd⟩ := hn
  have hd' : H < d := lt_of_not_ge fun h => not_lt_of_ge (hh d h) hd
  have hb := short_bound hp d
  unfold lmCap at hd
  exact ⟨d,mem_range.mpr (by omega),by omega⟩

theorem tilt_tail (u : ℝ) (hu : 0 ≤ u) (hh : K+1 ≤ H) (hm : m = K*(K+1)/2+t)
    (hs : S = greedySum lmCap (K+1) t) :
    (short H m S:ℝ) - N m S ≤
      (m+1:ℝ)*(price u (K+2)*product u (greedyList lmCap (K+1) t))/exp (H*u) := by
  subst S
  let B := partialWords H m (greedySum lmCap (K+1) t) \
    LMTransfer.layer m (greedySum lmCap (K+1) t)
  let P := product u (greedyList lmCap (K+1) t)
  have hp : 0 < P := product_pos _ _
  have ht : B ⊆ tree K m := fun _ hg =>
    (partial_structure hh hm (mem_sdiff.mp hg).1).1
  have hb : (B.card:ℝ)*(exp (H*u)/P) ≤ (m+1:ℝ)*price u (K+2) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans (b:=∑ g ∈ B, ∑ d ∈ range (m+1), tilted u K d g)
    · apply sum_le_sum
      intro g hg
      obtain ⟨d,hd,he⟩ := excess_pair hg
      refine le_trans ?_ (single_le_sum (f:=fun i => tilted u K i g)
        (fun _ _ => (tilted_pos _ _ _ _).le) hd)
      have hc : product u g = P := ((partial_structure hh hm
        (mem_sdiff.mp hg).1).2.map (price u)).prod_eq
      simp only [tilted,hc]
      apply div_le_div_of_nonneg_right _ hp.le
      apply le_trans _ (le_mul_of_one_le_left (exp_pos _).le
        (show 1 ≤ price u (g.headD (K+2)) by unfold price; linarith [Nat.cast_nonneg (α:=ℝ) (g.headD (K+2)),exp_pos u]))
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he.le) hu)
    rw [sum_comm,show (m+1:ℝ)*price u (K+2) =
        ∑ _d ∈ range (m+1), price u (K+2) by simp]
    exact sum_le_sum fun d _ => (sum_le_sum_of_subset_of_nonneg ht
      (fun l _ _ => (tilted_pos u K d l).le)).trans (tree_sum u K d m)
  have he : (B.card:ℝ) = (short H m (greedySum lmCap (K+1) t):ℝ) -
      N m (greedySum lmCap (K+1) t) := by
    rw [partial_eq,size]
    unfold B
    rw [card_sdiff (full_subset _ _ _),Nat.cast_sub (card_le_card (full_subset _ _ _))]
  rw [← he,le_div_iff₀ (exp_pos _),← mul_assoc]
  rw [← mul_div_assoc,div_le_iff₀ hp] at hb
  exact hb

end RulerInterval.Relative
#print axioms RulerInterval.Relative.tilt_tail
