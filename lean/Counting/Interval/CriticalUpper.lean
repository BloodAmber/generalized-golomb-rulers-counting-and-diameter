import Counting.Interval.CriticalBound

noncomputable section
namespace RulerInterval.Critical
open Finset Real Filter Layers.Scale Deletion MarkTilt Soft
open scoped Topology
variable {f : ℕ → ℕ} {r s c a t β : ℝ} {K n x : ℕ}

variable {v u : ℝ}

theorem Profile.tilt (hf : Profile f s) (hc : 0 < c)
    (hv : π^2/6/c+c*s/6-u < v) :
    ∀ᶠ n in atTop, ∀ S : Finset (Finset ℕ), S ⊆ sets n f →
      (∀ A ∈ S, u ≤ (1-c)*deficit (layer 1 n) A) →
      (S.card:ℝ) ≤ exp (mainTerm 1 (layer 1 n)+v*size (layer 1 n)) := by
  let r := s + (v-(π^2/6/c+c*s/6-u))/c
  have hr : s < r := lt_add_of_pos_right _ (div_pos (sub_pos.mpr hv) hc)
  have hm : π^2/6/c+c*r/6-u < v := by
    unfold r
    rw [mul_add,mul_div_cancel₀ _ hc.ne']
    linarith
  have hh := layer_limit one_pos
  filter_upwards [hh.eventually (hf.control hr),hh.eventually positive,
    hh.eventually (eventually_ge_atTop 4),
    (log_limit.comp hh).eventually (eventually_ge_atTop 4),
    (log_limit.comp hh).eventually (eventually_ge_atTop (4/c)),
    hh.eventually (((rate_limit hc r).sub_const u).eventually (gt_mem_nhds hm))]
    with n h hp hk hl hl' hrate
  intro S hs hb
  let K := layer 1 n
  have hn := (layer_bracket one_pos n).2
  rw [one_mul] at hn
  have hu : 4 ≤ c*log K := by rw [mul_comm]; exact (div_le_iff₀ hc).mp hl'
  apply (bound h hc (Nat.ofNat_le_cast.mpr hk) hl hu hn S hs hb).trans
  rw [exp_le_exp]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (le_of_lt hrate)
    (div_nonneg (sq_nonneg _) hp.2.le)) _

theorem upper
    (hf : Tendsto (fun i : ℕ => ((f i:ℝ)-i)*(log i)^2/i) atTop (𝓝 s))
    (hv : π^2/6+s/6 < v) :
    ∀ᶠ n in atTop, let K := layer 1 n
      log (sets n f).card ≤ mainTerm 1 K + v*((K:ℝ)^2/log K) := by
  filter_upwards [Profile.tilt hf one_pos (u:=0) (v:=v) (by simpa using hv)] with n hn
  have he : ∅ ∈ sets n f := by
    classical
    simp [sets,Marks.sorted,Marks.differences]
  have hz : 0 < ((sets n f).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,he⟩)
  exact (log_le_iff_le_exp hz).mpr (hn _ (Subset.refl _) (by simp))

end RulerInterval.Critical
#print axioms RulerInterval.Critical.Profile.tilt
#print axioms RulerInterval.Critical.upper
