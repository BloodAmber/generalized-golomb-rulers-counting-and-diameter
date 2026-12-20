import Counting.Interval.MarkTiltBound

noncomputable section
namespace RulerInterval.MarkTilt
open Finset Real Soft
variable {a t : ℝ} {n x y K : ℕ}

open Greedy Filter Layers.Scale
open scoped Topology
variable {c u : ℝ}

theorem tail (hc : 0 < c) {v : ℝ} (hv : v < π^2/6 + u - π^2/6/c) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset (Finset ℕ), S ⊆ sets n lmCap →
      (∀ A ∈ S, u ≤ (1-c)*deficit (layer 1 n) A) →
      (S.card:ℝ) ≤ (sets n lmCap).card * exp (-v*size (layer 1 n)) := by
  have hh := layer_limit one_pos
  have ht := (third_limit.add_const u).sub ((correction_limit hc).comp hh)
  filter_upwards [ht.eventually (lt_mem_nhds hv),hh.eventually positive,
    hh.eventually (eventually_ge_atTop 4),
    (log_limit.comp hh).eventually (eventually_ge_atTop 4),
    (log_limit.comp hh).eventually (eventually_ge_atTop (4/c))] with n h hp hk hl hl'
  intro S hs hb
  let K := layer 1 n
  have hn := (layer_bracket one_pos n).2
  rw [one_mul] at hn
  have hu : 4 ≤ c*log K := by rw [mul_comm]; exact (div_le_iff₀ hc).mp hl'
  apply (bound hc (Nat.ofNat_le_cast.mpr hk) hl hu hn S hs hb).trans
  have he : ∅ ∈ sets n lmCap := by
    classical
    simp [sets,Marks.sorted,Marks.differences]
  have hz : 0 < ((sets n lmCap).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,he⟩)
  rw [← exp_log hz,← exp_add,exp_le_exp]
  have hx : 0 < size K := div_pos (sq_pos_of_pos hp.1) hp.2
  change v < (log (sets n lmCap).card - mainTerm 1 K)/size K + u - correction c K at h
  have hm := mul_lt_mul_of_pos_right h hx
  rw [sub_mul,add_mul,div_mul_cancel₀ _ hx.ne'] at hm
  change mainTerm 1 K + (correction c K-u)*size K ≤ log (sets n lmCap).card + -v*size K
  linarith

def rateFn (d : ℝ) := (√d - √(π^2/6))^2

theorem deviations {d v : ℝ} (hd : 0 < d) (hv : v < rateFn d) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset (Finset ℕ), S ⊆ sets n lmCap →
      (∀ A ∈ S, (d-π^2/6)*(deficit (layer 1 n) A-d) ≥ 0) →
      (S.card:ℝ) ≤ (sets n lmCap).card * exp (-v*size (layer 1 n)) := by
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
  filter_upwards [tail hc hv] with n h
  intro S hs hb
  refine h S hs fun A ha => ?_
  have ht := hb A ha
  rcases lt_trichotomy d (π^2/6) with hlt|heq|hgt
  · have hu : 1 ≤ c := (one_le_div (by positivity)).mpr (Real.sqrt_le_sqrt hlt.le)
    have hw : deficit (layer 1 n) A ≤ d := by nlinarith
    exact mul_le_mul_of_nonpos_left hw (by linarith)
  · have hu : c = 1 := by unfold c; rw [heq,div_self (by positivity)]
    simp [hu]
  · have hu : c ≤ 1 := (div_le_one (by positivity)).mpr (Real.sqrt_le_sqrt hgt.le)
    have hw : d ≤ deficit (layer 1 n) A := by nlinarith
    exact mul_le_mul_of_nonneg_left hw (by linarith)

end RulerInterval.MarkTilt
#print axioms RulerInterval.MarkTilt.deviations
