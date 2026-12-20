import Counting.LowerBounds.DeletionLocal

noncomputable section
namespace RulerInterval.Deletion
open Finset Real Filter
open scoped Topology
variable {A B : Finset ℕ} {x d n : ℕ} {f g : ℕ → ℕ}

open Layers.Scale
variable {K : ℕ} {ε : ℝ}

open Greedy
variable {m : ℕ → ℕ} {y : ℝ}

open MarkTilt
open scoped Classical

def unusual (n : ℕ) (f : ℕ → ℕ) (ε : ℝ) :=
  (sets n f).filter fun A => ε ≤ |deficit (layer 1 n) A - π^2/6|

lemma shift_deficit (hk : 0 < (layer 1 n:ℝ)) (hl : 0 < log (layer 1 n))
    (hs : B ⊆ A) {j : ℕ} (hc : A.card ≤ B.card+j) :
    |deficit (layer 1 n) B - deficit (layer 1 n) A| ≤ j/widthAt n := by
  let K := layer 1 n
  have h1 : (B.card:ℝ) ≤ A.card := Nat.cast_le.mpr (card_le_card hs)
  have h2 : (A.card:ℝ) ≤ B.card+(j:ℝ) := by exact_mod_cast hc
  have he : deficit K B - deficit K A = ((A.card:ℝ)-B.card)/widthAt n := by
    change deficit K B - deficit K A = _ / ((K:ℝ)*unit 2 K)
    have hp : 0 < (K:ℝ) := hk
    have hy : 0 < log K := hl
    unfold deficit size unit
    field_simp
    ring
  have hw : 0 < widthAt n := by unfold widthAt unit; positivity
  rw [he,abs_of_nonneg (div_nonneg (sub_nonneg.mpr h1) hw.le)]
  exact div_le_div_of_nonneg_right (by linarith) hw.le

lemma shift_tail (hf : Near f) (he : 0 < ε) :
    ∀ᶠ n in atTop, (unusual n f ε).card ≤
      (exceptional n (ε/2)).card*(n+1)^distance f lmCap n := by
  filter_upwards [(layer_limit one_pos).eventually positive,
    (distance_limit hf near_lm).eventually (gt_mem_nhds (by positivity : 0 < ε/2))]
    with n hp hj
  apply compare_families (fun _ ha => (valid.mp (mem_filter.mp ha).1).1)
  intro A ha
  obtain ⟨ha,hh⟩ := mem_filter.mp ha
  obtain ⟨B,hb,hs,hc⟩ := minimal f lmCap n A ha
  refine ⟨B,mem_filter.mpr ⟨hb,?_⟩,hs,hc⟩
  have ht := shift_deficit hp.1 hp.2 hs hc
  have hu := abs_sub_le (deficit (layer 1 n) A) (deficit (layer 1 n) B) (π^2/6)
  rw [abs_sub_comm (deficit (layer 1 n) A) (deficit (layer 1 n) B)] at hu
  linarith

end RulerInterval.Deletion
#print axioms RulerInterval.Deletion.shift_tail
