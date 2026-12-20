import Counting.LowerBounds.CriticalLimit
import Counting.Interval.MarkTiltTypical
import Counting.LowerBounds.DeletionRate

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers Layers.Scale
open scoped Topology
variable {a b D p r s t : ℝ} {N K n : ℕ} {f : ℕ → ℕ} {q : ℕ → ℝ}

open MarkTilt
variable {c u v : ℝ}

def shifted (s : ℝ) (K : ℕ) (A : Finset ℕ) := deficit K A+s/6

theorem tail (hf : Profile f s) (hc : 0 < c) (hv : v < π^2/6 + u - π^2/6/c) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset (Finset ℕ), S ⊆ sets n f →
      (∀ A ∈ S, u ≤ (1-c)*shifted s (layer 1 n) A) →
      (S.card:ℝ) ≤ (sets n f).card * exp (-v*size (layer 1 n)) := by
  obtain ⟨w,hw,hw'⟩ := exists_between
    (show π^2/6/c+c*s/6-(u-(1-c)*(s/6)) < π^2/6+s/6-v by linarith)
  have hm : Tendsto (value f) atTop (𝓝 (π^2/6+s/6)) := by
    unfold value mainTerm
    simpa using coefficient hf
  filter_upwards [hf.tilt hc hw,hm.eventually (lt_mem_nhds
    (show w+v < π^2/6+s/6 by linarith)),(layer_limit one_pos).eventually positive]
    with n h ht hp
  intro S hs hb
  apply (h S hs (fun A ha => by have := hb A ha; unfold shifted at this; linarith)).trans
  let K := layer 1 n
  have hx : 0 < size K := div_pos (sq_pos_of_pos hp.1) hp.2
  change w+v < (log (sets n f).card-mainTerm 1 K)/size K at ht
  rw [← exp_log (Deletion.positive_count n f),← exp_add,exp_le_exp]
  change mainTerm 1 K + w*size K ≤ log (sets n f).card + -v*size K
  linarith [(lt_div_iff₀ hx).mp ht]

theorem deviations (hf : Profile f s) {d v : ℝ} (hd : 0 < d) (hv : v < rateFn d) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset (Finset ℕ), S ⊆ sets n f →
      (∀ A ∈ S, (d-π^2/6)*(shifted s (layer 1 n) A-d) ≥ 0) →
      (S.card:ℝ) ≤ (sets n f).card * exp (-v*size (layer 1 n)) := by
  let c := √(π^2/6)/√d
  have hp : 0 < π^2/6 := by positivity
  have hc : 0 < c := by unfold c; positivity
  have he : rateFn d = π^2/6 + (1-c)*d - π^2/6/c := by
    have h1 := Real.sq_sqrt hp.le
    have h2 := Real.sq_sqrt hd.le
    unfold rateFn c
    have h3 : π^2/6/(√(π^2/6)/√d) = √(π^2/6)*√d := by
      rw [div_div_eq_mul_div,div_eq_iff (by positivity)]
      linarith [congrArg (fun z : ℝ => z*√d) h1]
    rw [h3]
    have h4 : √(π^2/6)/√d*d = √(π^2/6)*√d := by
      rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
      linarith [congrArg (fun z : ℝ => √(π^2/6)*z) h2]
    linarith
  rw [he] at hv
  filter_upwards [tail hf hc hv] with n h
  intro S hs hb
  refine h S hs fun A ha => ?_
  have ht := hb A ha
  rcases lt_trichotomy d (π^2/6) with hlt|heq|hgt
  · have hu : 1 ≤ c := (one_le_div (by positivity)).mpr (Real.sqrt_le_sqrt hlt.le)
    have hw : shifted s (layer 1 n) A ≤ d := by nlinarith
    exact mul_le_mul_of_nonpos_left hw (by linarith)
  · have hu : c = 1 := by unfold c; rw [heq,div_self (by positivity)]
    simp [hu]
  · have hu : c ≤ 1 := (div_le_one (by positivity)).mpr (Real.sqrt_le_sqrt hgt.le)
    have hw : d ≤ shifted s (layer 1 n) A := by nlinarith
    exact mul_le_mul_of_nonneg_left hw (by linarith)

end RulerInterval.Critical
#print axioms RulerInterval.Critical.deviations
