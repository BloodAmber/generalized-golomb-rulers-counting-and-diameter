import Counting.Relative.FineTrim

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology
variable {K n H m S L D : ℕ}
open Layers Marks
open scoped Classical

lemma joint_bounds : ∀ᶠ n in atTop, let K := layer 1 n
    ∀ S, nearEnd n S → ∀ m : ℕ, 0 < gapDeficit K m →
    (Layers.slice n (m+buffer K)).card ≤ LMTransfer.N (m+1) S*(n+1)^(buffer K+2) ∧
    LMTransfer.N (m+1) S ≤ (Layers.slice n (m+1)).card := by
  have hh := layer_limit one_pos
  filter_upwards [hh.eventually cap_window,hh.eventually window_large,
    hh.eventually (eventually_ge_atTop 30),(log_limit.comp hh).eventually (eventually_ge_atTop 2)]
    with n hc hw hk hl
  intro K S hs m hm
  let L := window K
  have hL : L ≤ n := by
    apply (Nat.cast_le (α:=ℝ)).mp
    exact (window_small (K:=K) hl).1.trans (by simpa [K] using (layer_bracket one_pos n).1)
  have h0 : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by unfold K; omega)
  change 2 ≤ log K at hl
  have hp : 0 < log K := by linarith
  have h1 : 0 < (K:ℝ)*unit 2 K := by unfold unit; positivity
  rw [gapDeficit,lt_div_iff₀ h1] at hm
  have hm' : m ≤ K^2 := by
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    linarith [sq_nonneg (K:ℝ)]
  change 8*K^2 ≤ L at hw
  have hS : n ≤ S + L/2 := hs.2
  have h2 : 1 ≤ K^2 := one_le_pow₀ (by change 30 ≤ K at hk; omega)
  have hpad := fixed_pad (by omega : n-L+m+2 ≤ S)
  refine ⟨(trim hc hL m).trans ?_,fixed_upper hs.1 _⟩
  apply le_trans (Nat.mul_le_mul_right _ hpad)
  rw [pow_add]
  calc
    _ ≤ ((n+1)^2*LMTransfer.N (m+1) S)*(n+1)^buffer K := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
    _ = _ := by ring

lemma buffer_limit : Tendsto (fun K : ℕ => (buffer K:ℝ)/((K:ℝ)*unit 2 K)) atTop (𝓝 0) := by
  have ht := log_limit.inv_tendsto_atTop.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun K => by unfold unit; positivity
  filter_upwards [Layers.Scale.positive] with K hp
  obtain ⟨hk,hl⟩ := hp
  apply le_trans (div_le_div_of_nonneg_right (Nat.floor_le (sq_nonneg (unit 2 K)))
    (by unfold unit; positivity))
  unfold unit
  apply le_of_eq
  field_simp
  ring

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.joint_bounds
#print axioms RulerInterval.Relative.Fine.buffer_limit
