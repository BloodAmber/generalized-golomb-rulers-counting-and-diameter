import Counting.LowerBounds.CriticalPolynomial

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers.Scale MarkTilt Deletion
open scoped Topology
variable {K n j : ℕ} {f : ℕ → ℕ} {c d r s t u v : ℝ}

lemma pressure_upper (hf : Profile f s) (hc : 0 < c)
    (ht : π^2/6/c+c*s/6 < t) : ∀ᶠ n in atTop, pressure f c n < t := by
  obtain ⟨r,hr,hr'⟩ := exists_between (show s < 6*(t-π^2/6/c)/c from
    (lt_div_iff₀ hc).mpr (by linarith))
  have hm : π^2/6/c+c*r/6 < t := by linarith [(lt_div_iff₀ hc).mp hr']
  have hu : Tendsto (fun K : ℕ => (log K)^2/(K:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hv := (rate_limit hc r).add (hu.const_mul 4)
  rw [mul_zero,add_zero] at hv
  have hh := layer_limit one_pos
  filter_upwards [hh.eventually (hf.control hr),hh.eventually positive,
    hh.eventually (eventually_ge_atTop 4),
    (log_limit.comp hh).eventually (eventually_ge_atTop 4),
    (log_limit.comp hh).eventually (eventually_ge_atTop (4/c)),
    hh.eventually (hv.eventually (gt_mem_nhds hm))] with n h hp hk hl hl' hrate
  let K := layer 1 n
  have hn := (layer_bracket one_pos n).2
  rw [one_mul] at hn
  have hb : 4 ≤ c*log K := by rw [mul_comm]; exact (div_le_iff₀ hc).mp hl'
  have hk' : 4 ≤ (K:ℝ) := Nat.ofNat_le_cast.mpr hk
  have he := log_le_log (partition_pos f c n) (h.partition_upper hc hk' hl hb hn rfl)
  rw [log_mul (by positivity) (by positivity),log_exp] at he
  have hx : 0 < (K:ℝ) := hp.1
  have hy : 0 < log K := hp.2
  have hs : 0 < size K := by unfold size; positivity
  apply lt_of_le_of_lt _ hrate
  change (log (partition f c n)-centerCost c K)/size K ≤ rate c r K+4*((log K)^2/K)
  rw [div_le_iff₀ hs,add_mul,
    show 4*((log K)^2/K)*size K = 4*K*log K by unfold size; field_simp; ring]
  linarith only [he,log_size hk' hn,mul_le_mul_of_nonneg_right hk' hy.le,hy]

lemma pressure_slice (hp : 0 < (K:ℝ)) (hl : 0 < log K) (he : layer 1 n = K)
    (hpos : 0 < (fixed n f j).card) (c : ℝ) :
    localRate n f j + (1-c)*(gapDeficit K j-((K:ℝ)*unit 2 K)⁻¹) ≤ pressure f c n := by
  have h1 := sum_le_sum_of_subset_of_nonneg
    (show fixed n f j ⊆ sets n f from filter_subset _ _)
    (f:=fun A => activity c (layer 1 n)^A.card)
    (fun _ _ _ => by unfold activity; positivity)
  change (∑ A ∈ (sets n f).filter (fun A => A.card = j+1), activity c (layer 1 n)^A.card) ≤
    partition f c n at h1
  rw [slice_term,he] at h1
  have hx : 0 < ((fixed n f j).card:ℝ) := Nat.cast_pos.mpr hpos
  have h2 := log_le_log (mul_pos hx (exp_pos _)) h1
  rw [log_mul hx.ne' (exp_pos _).ne',log_exp] at h2
  have hs : 0 < size K := by unfold size; positivity
  have h3 : gapDeficit K j-((K:ℝ)*unit 2 K)⁻¹ =
      ((K:ℝ)^2/2-((j+1:ℕ):ℝ))*log K/size K := by
    unfold gapDeficit unit size
    push_cast
    field_simp
    ring
  unfold localRate pressure
  rw [he,h3,le_div_iff₀ hs,add_mul,div_mul_cancel₀ _ hs.ne',mul_assoc (1-c),div_mul_cancel₀ _ hs.ne']
  unfold centerCost
  linarith only [h2]

end RulerInterval.Critical
#print axioms RulerInterval.Critical.pressure_upper
#print axioms RulerInterval.Critical.pressure_slice
