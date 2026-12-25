import Counting.Relative.SparseParameters

namespace RulerInterval.Relative.Fine
open Greedy Finset Marks Layers Real Filter Layers.Scale

lemma sparse_factor {H m S n a : ℕ} (hn : S < n) (hl : n-S+H ≤ a) (hs : 2 ≤ S)
    (ha : 2*a ≤ n)
    (hc : ∀ A ∈ sets n lmCap, A.card < n / (2*a) * (m+1))
    (hd : sumShort H S S ≤ 2 * directed S) :
    intervals n ≤ directed S * (n+1)^(m+5) := by
  have hp := sparse_pad (p:=n-a) (H:=H) (by omega) hs (by omega)
  apply (sparse_count (H:=H) (by omega) hc).trans
  calc
    _ ≤ (n+1) * ((n+1)^3 * ((n+1)*directed S)) * (n+1)^m := by
      have hu := hp.trans (Nat.mul_le_mul_left _ (hd.trans
        (Nat.mul_le_mul_right _ (show 2 ≤ n+1 by omega))))
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega)
        (hu.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))))
    _ = _ := by rw [pow_add]; ring

theorem sparse_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ S : ℕ, nearEnd n S →
      ((n-S:ℕ):ℝ) ≤ ε/192 * scale (layer 1 n) →
      (directed S:ℝ) ≤ intervals n ∧
      (intervals n:ℝ) ≤ directed S * exp (ε * unit 1 (layer 1 n)) := by
  let δ := ε/96
  have hδ : 0 < δ := by unfold δ; positivity
  have hq : accurate margin := Eventually.of_forall fun _ _ _ => by simp
  have ht := layer_limit one_pos
  filter_upwards [comparison,choice_bound hq (half_pos hδ),sparse_parameters hδ,directed_error hq,
    ht.eventually (eventually_ge_atTop 30),
    (large_scale.comp ht).eventually (eventually_ge_atTop 0),
    ((unit_limit 2).comp ht).eventually (eventually_ge_atTop (40/ε)),
    (log_limit.comp ht).eventually (eventually_ge_atTop 1)]
    with n hcomp hc hp hd hk hw' hu hl
  intro S hs hdist
  have hn := hs.1
  let K := layer 1 n
  let H := stop margin n
  change 30 ≤ K at hk
  change 0 ≤ scale K at hw'
  change 40/ε ≤ unit 2 K at hu
  change 1 ≤ log K at hl
  have hk' : (4:ℝ) ≤ K := by exact_mod_cast (show 4 ≤ K by omega)
  have hsmall : ((n-S+H:ℕ):ℝ) ≤ δ * scale K := by
    have hc' : (H:ℝ)+1 ≤ δ/2 * scale K := hc.2
    change ((n-S:ℕ):ℝ) ≤ ε/192 * scale K at hdist
    rw [Nat.cast_add]
    unfold δ at *
    linarith only [hc',hdist]
  obtain ⟨ha,m,hm,hf⟩ := hp (n-S+H) (by omega) hsmall
  have hh := (hcomp S hs).1
  have hD : sumShort H S S ≤ 2 * directed S := by
    have hb : exp (-(scale K/2)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have hd' := (hd S hs).2
    change (sumShort H S S:ℝ) - directed S ≤ directed S * exp (-(scale K/2)) at hd'
    have : (sumShort H S S:ℝ) ≤ 2*directed S := by
      linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) (directed S))]
    exact_mod_cast this
  refine ⟨Nat.cast_le.mpr (slice_le hs.1),?_⟩
  have hf' := Nat.cast_le (α:=ℝ) |>.mpr (sparse_factor hn le_rfl hh ha hf hD)
  push_cast at hf'
  apply hf'.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← exp_log (by positivity : 0 < (n:ℝ)+1), ← exp_nat_mul, exp_le_exp]
  have hb := Deletion.log_size (n:=n) hk' (by simpa using (layer_bracket one_pos n).2)
  change (m:ℝ) ≤ 12*δ*unit 2 K at hm
  calc
    _ ≤ (ε/4 * unit 2 K) * (4*log K) := by
      apply mul_le_mul _ hb (log_nonneg (by simp)) (by have hlog : 0 < log K := lt_of_lt_of_le zero_lt_one hl; unfold unit; positivity)
      push_cast
      unfold δ at hm
      linarith [(div_le_iff₀ he).mp hu]
    _ = _ := by
      have hlog : 0 < log K := by linarith
      change _ = ε*unit 1 K
      unfold unit
      field_simp
      ring

theorem sparse_comparison {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ S in atTop, (directed S:ℝ) ≤ intervals (S+1) ∧
      (intervals (S+1):ℝ) ≤ directed S * exp (ε * unit 1 (layer 1 (S+1))) := by
  have ht : Tendsto (fun S : ℕ => S+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  filter_upwards [ht.eventually (sparse_uniform he),final_span,
    (large_scale.comp ((layer_limit one_pos).comp ht)).eventually
      (eventually_ge_atTop (192/ε))] with S h hs hl
  apply h S hs
  change 192/ε ≤ scale (layer 1 (S+1)) at hl
  rw [show S+1-S = 1 by omega,Nat.cast_one]
  linarith [(div_le_iff₀ he).mp hl]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.sparse_comparison
