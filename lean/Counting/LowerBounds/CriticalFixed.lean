import Counting.LowerBounds.CriticalPositive
import Counting.LowerBounds.CriticalLimit

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers Layers.Scale
open scoped Topology
variable {a b D p r s t : ℝ} {N K n : ℕ} {f : ℕ → ℕ} {q : ℕ → ℝ}
open MarkTilt
variable {d : ℝ} {m : ℕ → ℕ}

open Deletion

theorem Profile.fixed_limit (hf : Profile f s) (hd : 0 < d+s/6)
    (hm : Tendsto (fun n => gapDeficit (layer 1 n) (m n)) atTop (𝓝 d)) :
    Tendsto (fun n => localRate n f (m n)) atTop (𝓝 (2*√(π^2/6)*√(d+s/6)-d)) := by
  have hh := layer_limit one_pos
  apply tendsto_order.2
  constructor
  · intro t ht
    filter_upwards [hf.local_lower hd hm ht,hf.positive_fixed hd hm,hh.eventually positive]
      with n hn hp hk
    have hx : 0 < size (layer 1 n) := div_pos (sq_pos_of_pos hk.1) hk.2
    have hy : 0 < (countFor (wide f) n (m n):ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    rw [localRate,lt_div_iff₀ hx]
    linarith only [hn,log_le_log hy (Nat.cast_le.mpr hp.2)]
  intro t ht
  let y := d+s/6
  let c := √(π^2/6)/√y
  have hp : 0 < π^2/6 := by positivity
  have hy : 0 < y := hd
  have hc : 0 < c := by unfold c; positivity
  have h1 : π^2/6/c = √(π^2/6)*√y := by
    unfold c
    rw [div_div_eq_mul_div,div_eq_iff (by positivity)]
    linarith [congrArg (fun z : ℝ => z*√y) (Real.sq_sqrt hp.le)]
  have h2 : c*y = √(π^2/6)*√y := by
    unfold c
    rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
    linarith [congrArg (fun z : ℝ => z*√(π^2/6)) (Real.sq_sqrt hy.le)]
  have he : π^2/6/c+c*s/6-(1-c)*d < t := by
    change 2*√(π^2/6)*√y-d < t at ht
    rw [show c*y = c*d+c*s/6 by unfold y; ring] at h2
    linarith only [ht,h1,h2]
  obtain ⟨u,hu,hu'⟩ := exists_between (show π^2/6/c+c*s/6-t < (1-c)*d by linarith)
  obtain ⟨v,hv,hv'⟩ := exists_between (show π^2/6/c+c*s/6-u < t by linarith)
  have hm' := (hm.sub (extra.comp hh)).const_mul (1-c)
  rw [sub_zero] at hm'
  filter_upwards [hf.tilt hc hv,hm'.eventually (lt_mem_nhds hu'),
    hf.positive_fixed hd hm,hh.eventually positive] with n h hu hpos hk
  let K := layer 1 n
  have hbad (A) (ha : A ∈ fixed n f (m n)) : u ≤ (1-c)*deficit K A := by
    apply le_trans (le_of_lt hu)
    apply le_of_eq
    congr 1
    unfold deficit gapDeficit size unit
    rw [(mem_filter.mp ha).2]
    push_cast
    have h1 : 0 < (K:ℝ) := hk.1
    have h2 : 0 < log K := hk.2
    field_simp
    ring
  have hcard : 0 < ((fixed n f (m n)).card:ℝ) := Nat.cast_pos.mpr hpos.1
  have hlog := log_le_log hcard (h _ (filter_subset _ _) hbad)
  rw [log_exp] at hlog
  have hx : 0 < size (layer 1 n) := div_pos (sq_pos_of_pos hk.1) hk.2
  apply lt_of_le_of_lt _ hv'
  rw [localRate,div_le_iff₀ hx]
  linarith only [hlog]

end RulerInterval.Critical
#print axioms RulerInterval.Critical.Profile.fixed_limit
