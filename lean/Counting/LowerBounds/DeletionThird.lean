import Counting.LowerBounds.DeletionRate

noncomputable section
namespace RulerInterval.Deletion
open Finset Real Filter
open scoped Topology
variable {A B : Finset ℕ} {x d n : ℕ} {f g : ℕ → ℕ}

open Layers.Scale
variable {K : ℕ} {ε : ℝ}

def remainder (f : ℕ → ℕ) (n : ℕ) :=
  let K := layer 1 n
  (log (sets n f).card - mainTerm 1 K)/((K:ℝ)^2/log K)

lemma stability (hf : Near f) (hg : Near g) (he : 0 < ε) :
    ∀ᶠ n in atTop, remainder f n ≤ remainder g n + 64*ε := by
  filter_upwards [log_comparison hf hg he,(layer_limit one_pos).eventually positive]
    with n hh hp
  unfold remainder
  dsimp only
  have hx := hp.1
  have hy := hp.2
  have ht : 0 < (layer 1 n:ℝ)^2/log (layer 1 n) := by positivity
  rw [div_le_iff₀ ht,add_mul,div_mul_cancel₀ _ ht.ne']
  linarith

theorem universal (hf : Near f) :
    Tendsto (remainder f) atTop (𝓝 (π^2/6)) := by
  have hm : Tendsto (remainder Greedy.lmCap) atTop (𝓝 (π^2/6)) := third_limit
  apply tendsto_order.2
  constructor
  · intro t ht
    obtain ⟨s,hs,hs'⟩ := exists_between ht
    filter_upwards [hm.eventually (lt_mem_nhds hs'),
      stability near_lm hf (by linarith : 0 < (s-t)/64)] with n hn hh
    linarith
  · intro t ht
    obtain ⟨s,hs,hs'⟩ := exists_between ht
    filter_upwards [hm.eventually (gt_mem_nhds hs),
      stability hf near_lm (by linarith : 0 < (t-s)/64)] with n hn hh
    linarith

theorem stable_third_term
    (hf : Tendsto (fun i : ℕ => ((f i:ℝ)-i)*(log i)^2/i) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => let K := layer 1 n
      (log (sets n f).card - (K:ℝ)^2/2*(log K-1/2))/((K:ℝ)^2/log K))
      atTop (𝓝 (π^2/6)) := by
  have h := universal hf
  unfold remainder mainTerm at h
  simpa using h

end RulerInterval.Deletion
#print axioms RulerInterval.Deletion.stable_third_term
