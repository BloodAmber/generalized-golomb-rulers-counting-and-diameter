import Counting.LowerBounds.DeletionThird
import Counting.LowerBounds.DeletionDistance
import Counting.Interval.MarkTiltCount

noncomputable section
namespace RulerInterval.Deletion
open Finset Real Filter
open scoped Topology
variable {A B : Finset ℕ} {x d n : ℕ} {f g : ℕ → ℕ}

open Layers.Scale
variable {K : ℕ} {ε : ℝ}

open Greedy
variable {m : ℕ → ℕ} {y : ℝ}

def fixed (n : ℕ) (f : ℕ → ℕ) (m : ℕ) :=
  (sets n f).filter fun A => A.card = m+1

lemma slice_le (f g : ℕ → ℕ) (n j : ℕ) :
    (fixed n f (j+distance f g n)).card ≤
      (fixed n g j).card*(n+1)^distance f g n := by
  apply compare_families (fun _ ha => (valid.mp (mem_filter.mp ha).1).1)
  intro A ha
  obtain ⟨ha,hc⟩ := mem_filter.mp ha
  obtain ⟨B,hb,hs,hh⟩ := minimal f g n A ha
  obtain ⟨C,hC,hC'⟩ := exists_subset_card_eq (show j+1 ≤ B.card by omega)
  obtain ⟨hn,hg⟩ := valid.mp hb
  have h : C ∈ sets n g := valid.mpr ⟨hC.trans hn,
    fun i => (card_le_card (starts_mono hC i)).trans (hg i)⟩
  exact ⟨C,mem_filter.mpr ⟨h,hC'⟩,hC.trans hs,by omega⟩

lemma plus_limit (hf : Near f) (hg : Near g)
    (hm : Tendsto (fun n => gapDeficit (layer 1 n) (m n)) atTop (𝓝 y)) :
    Tendsto (fun n => gapDeficit (layer 1 n) (m n+distance f g n)) atTop (𝓝 y) := by
  have h := hm.sub (distance_limit hf hg)
  rw [sub_zero] at h
  exact h.congr fun n => by unfold gapDeficit widthAt; rw [Nat.cast_add,← sub_div,sub_sub]

lemma enough (hf : Near f) (hg : Near g)
    (hm : Tendsto (fun n => gapDeficit (layer 1 n) (m n)) atTop (𝓝 y)) :
    ∀ᶠ n in atTop, distance f g n ≤ m n := by
  have hh := (hm.add (distance_limit hf hg)).mul
    ((log_limit.comp (layer_limit one_pos)).inv_tendsto_atTop.pow 2)
  norm_num at hh
  filter_upwards [hh.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    (layer_limit one_pos).eventually positive] with n h hp
  let K := layer 1 n
  have h1 : 0 < (K:ℝ) := hp.1
  have h2 : 0 < log K := hp.2
  have he : gapDeficit K (m n) + (distance f g n:ℝ)/widthAt n =
      ((K:ℝ)^2/2-m n+distance f g n)/((K:ℝ)*unit 2 K) := by
    unfold gapDeficit widthAt
    rw [← add_div]
  change (gapDeficit K (m n) + (distance f g n:ℝ)/widthAt n)*((log K)^2)⁻¹ < 1/2 at h
  rw [he,unit,← div_eq_mul_inv] at h
  field_simp at h
  rw [div_lt_iff₀ (by positivity)] at h
  apply (Nat.cast_le (α:=ℝ)).mp
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos h2)
  linarith

lemma minus_limit (hf : Near f) (hg : Near g)
    (hm : Tendsto (fun n => gapDeficit (layer 1 n) (m n)) atTop (𝓝 y)) :
    Tendsto (fun n => gapDeficit (layer 1 n) (m n-distance f g n)) atTop (𝓝 y) := by
  have h := hm.add (distance_limit hf hg)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [enough hf hg hm] with n hn
  unfold gapDeficit widthAt
  rw [Nat.cast_sub hn,← add_div,sub_sub_eq_add_sub]
  ring

end RulerInterval.Deletion
#print axioms RulerInterval.Deletion.slice_le
#print axioms RulerInterval.Deletion.minus_limit
