import Counting.Relative.FineFiber

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology
variable {K n H m S L D : ℕ}
open Layers Marks
open scoped Classical

open Deletion

def buffer (K : ℕ) := ⌊(unit 2 K)^2⌋₊

lemma cap_window : ∀ᶠ K in atTop, ∀ A ∈ sets (window K) lmCap, A.card ≤ buffer K := by
  filter_upwards [log_limit.eventually (eventually_ge_atTop 2),
    ((layer_limit one_pos).comp window_limit).eventually (eventually_ge_atTop 8)] with K hl hj
  intro A ha
  let j := layer 1 (window K)
  change 8 ≤ j at hj
  have hj' : (8:ℝ) ≤ j := by exact_mod_cast hj
  have hh := cut_size (n:=window K) (by change 1 ≤ j; omega) (le_refl _)
    ((cut_sandwich (by change 1 ≤ j; omega) (le_refl _)).1 ha)
  apply Nat.le_floor
  apply le_trans _ (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) j) (window_small hl).2.1 2)
  change (A.card:ℝ) ≤ (j:ℝ)^2/2+4*j at hh
  nlinarith

lemma trim (h : ∀ A ∈ sets L lmCap, A.card ≤ D) (hl : L ≤ n) (m : ℕ) :
    (Layers.slice n (m+D)).card ≤ (Layers.slice (n-L) m).card*(n+1)^D := by
  apply compare_families (fun _ ha => (valid.mp (mem_filter.mp ha).1).1)
  intro A ha
  obtain ⟨ha,hc⟩ := mem_filter.mp ha
  obtain ⟨hn,hg⟩ := valid.mp ha
  let B := A ∩ range (n-L)
  have ht : A ⊆ B ∪ (block A (n-L) L).image (fun x => n-L+x) := by
    intro x hx
    have hu := mem_range.mp (hn hx)
    rw [mem_union]
    by_cases hh : x < n-L
    · exact Or.inl (mem_inter.mpr ⟨hx,mem_range.mpr hh⟩)
    have he : n-L+(x-(n-L)) = x := by omega
    exact Or.inr (mem_image.mpr ⟨x-(n-L),mem_filter.mpr
      ⟨mem_range.mpr (by omega),by rw [he]; exact hx⟩,he⟩)
  have hb := (card_le_card ht).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans (h _ (block_mem ha (n-L) L))) _))
  obtain ⟨C,hC,he⟩ := exists_subset_card_eq (show m+1 ≤ B.card by omega)
  have hu : C ⊆ A := hC.trans inter_subset_left
  have hv : C ∈ sets (n-L) lmCap := valid.mpr ⟨hC.trans inter_subset_right,
    fun i => (card_le_card (starts_mono hu i)).trans (hg i)⟩
  exact ⟨C,mem_filter.mpr ⟨hv,he⟩,hu,by omega⟩

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.trim
