import Counting.LowerBounds.CriticalCeiling
import Counting.LowerBounds.CriticalPositive
import Counting.LowerBounds.CriticalTarget

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers Layers.Scale
open scoped Topology
variable {a b D p r s t : ℝ} {N K n : ℕ} {f : ℕ → ℕ} {q : ℕ → ℝ}
open MarkTilt
variable {d : ℝ} {m : ℕ → ℕ}

open Deletion
def maximum (f : ℕ → ℕ) (n : ℕ) := (sets n f).sup Finset.card

lemma attained (f : ℕ → ℕ) (n : ℕ) :
    ∃ A ∈ sets n f, A.card = maximum f n := by
  have hh := card_pos.mp (Nat.cast_pos.mp (positive_count n f))
  obtain ⟨A,ha,he⟩ := exists_max_image (sets n f) Finset.card hh
  exact ⟨A,ha,le_antisymm (le_sup (f:=Finset.card) ha) (Finset.sup_le he)⟩

lemma ceiling_error :
    Tendsto (fun K : ℕ => (3*(unit 2 K)^2+4*K)/(K*unit 2 K)) atTop (𝓝 0) := by
  have ht := ((log_limit.inv_tendsto_atTop.pow 2).const_mul 3).add
    ((unit_limit 2).inv_tendsto_atTop.const_mul 4)
  norm_num at ht
  apply ht.congr'
  filter_upwards [positive] with K hk
  obtain ⟨hp,hl⟩ := hk
  simp only [unit,Pi.inv_apply]
  field_simp
  ring

theorem maximum_limit
    (hf : Tendsto (fun i : ℕ => ((f i:ℝ)-i)*(log i)^2/i) atTop (𝓝 s)) :
    Tendsto (fun n => gapDeficit (layer 1 n) (maximum f n)) atTop (𝓝 (-s/6)) := by
  have hh := layer_limit one_pos
  apply tendsto_order.2
  constructor
  · intro t ht
    obtain ⟨r,hr,hr'⟩ := exists_between (show s < -6*t by linarith)
    filter_upwards [hh.eventually (Profile.control hf hr),hh.eventually positive,
      hh.eventually (eventually_ge_atTop 1),
      hh.eventually (ceiling_error.eventually (gt_mem_nhds (show 0 < -r/6-t by linarith)))]
      with n hg hk hk' he
    let K := layer 1 n
    have hp : 0 < (K:ℝ) := hk.1
    have hl : 0 < log K := hk.2
    have hx : 0 < (K:ℝ)*unit 2 K := by unfold unit; positivity
    have hn := (layer_bracket one_pos n).2
    rw [one_mul] at hn
    obtain ⟨A,ha,heq⟩ := attained f n
    have h := hg.ceiling (Nat.one_le_cast.mpr hk') hl hn ha
    rw [heq] at h
    rw [gapDeficit,lt_div_iff₀ hx]
    linarith only [h,(div_lt_iff₀ hx).mp he]
  intro t ht
  obtain ⟨d,hd,hd'⟩ := exists_between ht
  let m := fun n => target d (layer 1 n)
  have hm : Tendsto (fun n => gapDeficit (layer 1 n) (m n)) atTop (𝓝 d) :=
    (target_limit d).comp hh
  filter_upwards [Profile.positive_fixed hf (by linarith : 0 < d+s/6) hm,
    hm.eventually (gt_mem_nhds hd'),hh.eventually positive] with n hp hn hk
  obtain ⟨A,ha⟩ := card_pos.mp hp.1
  obtain ⟨hA,hc⟩ := mem_filter.mp ha
  have hm' : m n ≤ maximum f n :=
    (show m n ≤ A.card by omega).trans (le_sup (f:=Finset.card) hA)
  obtain ⟨hx,hy⟩ := hk
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (sub_le_sub_left (Nat.cast_le.mpr hm') _) (by unfold unit; positivity)) hn

end RulerInterval.Critical
#print axioms RulerInterval.Critical.maximum_limit
