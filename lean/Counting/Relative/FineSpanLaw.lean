import Counting.Relative.FinePoint
import Counting.LowerBounds.CriticalLDP

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology
variable {K n H m S L D : ℕ}
open Layers Marks
open scoped Classical
open MarkTilt
variable {r : ℕ → ℕ} {d ε v w : ℝ}
variable {E : Set ℝ}

def sizes (n S : ℕ) (E : Set ℝ) :=
  (range (S+1)).filter fun m => gapDeficit (layer 1 n) (m+1) ∈ E

def chance (b : Bool) (n S : ℕ) (E : Set ℝ) :=
  ((∑ m ∈ sizes n S E, cell b m S : ℕ):ℝ) / pop b S

lemma population (b : Bool) (S : ℕ) : ∑ m ∈ range (S+1), cell b m S = pop b S := by
  cases b
  · rfl
  exact ((orbits_bounded (m:=S) (S:=S) (fun hg => layer_le hg)).2).symm

lemma event_le (hs : S < n) (b : Bool) (E : Set ℝ) :
    ∑ m ∈ sizes n S E, cell b m S ≤ (Critical.event lmCap 0 n E).card := by
  let F := Critical.event lmCap 0 n E
  let g := fun A : Finset ℕ => A.card-1
  apply le_trans _ (card_le_card (filter_subset (fun A => g A ∈ sizes n S E) F))
  rw [← sum_card_fiberwise_eq_card_filter]
  refine sum_le_sum fun m hm => ?_
  apply ((size_bracket (cell_size b m S)).1.trans (fixed_upper hs m)).trans
  apply card_le_card
  intro A ha
  obtain ⟨ha,hc⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨ha,?_⟩,by simp [g,hc]⟩
  have he : Critical.shifted 0 (layer 1 n) A = gapDeficit (layer 1 n) (m+1) := by
    unfold Critical.shifted MarkTilt.deficit gapDeficit unit MarkTilt.size
    rw [hc]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  rw [he]
  exact (mem_filter.mp hm).2

lemma linear_profile : Critical.Profile lmCap 0 := by
  have ht := (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := ht.neg
  rw [neg_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with i hi
  simp only [Function.comp_apply,lmCap,Nat.cast_sub hi,Nat.cast_one]
  ring

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.event_le
#print axioms RulerInterval.Relative.Fine.population
#print axioms RulerInterval.Relative.Fine.linear_profile
