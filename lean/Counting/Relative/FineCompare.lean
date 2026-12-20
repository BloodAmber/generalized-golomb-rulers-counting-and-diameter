import Counting.Relative.FineWindow
import Counting.Relative.FinePad
import Counting.Relative.FineSlice

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology
variable {K n H m S L D : ℕ}

def nearEnd (n S : ℕ) := S < n ∧ n ≤ S + window (layer 1 n)/2

lemma overhead : ∀ᶠ K : ℕ in atTop, ((K:ℝ)^4)^3 ≤ exp (scale K/4) := by
  filter_upwards [(unit_limit 3).eventually (eventually_ge_atTop 48),
    Layers.Scale.positive,eventually_ge_atTop 1] with K hu hp hk
  have h : (1:ℝ) ≤ K := by exact_mod_cast hk
  rw [← log_le_log_iff (by have := hp.1; positivity) (exp_pos _),log_pow,log_pow,log_exp]
  push_cast
  have he : scale K = unit 3 K * K * log K := by
    have := hp.2
    unfold scale unit loss
    field_simp
    ring
  rw [he]
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul hu h (by norm_num) (by linarith)) hp.2.le]

theorem comparison : ∀ᶠ n in atTop, ∀ S, nearEnd n S →
    2 ≤ S ∧ (directed S:ℝ) ≤ intervals n ∧
    (intervals n:ℝ) ≤ directed S * exp (scale (layer 1 n)/2) := by
  have hh := layer_limit one_pos
  filter_upwards [hh.eventually window_cost,hh.eventually window_large,hh.eventually overhead,
    hh.eventually (eventually_ge_atTop 30),(log_limit.comp hh).eventually (eventually_ge_atTop 4)]
    with n hc hw ho hk hl
  intro S hs
  let K := layer 1 n
  let L := window K
  let m := n-L
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  have hb := layer_bracket one_pos n
  have hn : n ≤ K^3 := by
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    change (n:ℝ) ≤ (K:ℝ)^3
    have hN : (n:ℝ) ≤ 1*((K:ℝ)+1)^3/3 := hb.2
    nlinarith [mul_le_mul_of_nonneg_right hk' (sq_nonneg (K:ℝ))]
  have hL : L ≤ n := by
    apply (Nat.cast_le (α:=ℝ)).mp
    exact (window_small (K:=K) (by change 4 ≤ log K at hl; linarith)).1.trans
      (by simpa using hb.1)
  change 8*K^2 ≤ L at hw
  have hS : n ≤ S + L/2 := hs.2
  have hk0 : 30 ≤ K := hk
  have h2 : 1 ≤ K^2 := one_le_pow₀ (by omega)
  have hm : m+2*K^2+2 ≤ S := by unfold m; omega
  refine ⟨by omega,Nat.cast_le.mpr (slice_le hs.1),?_⟩
  have hd := pad_interval (K:=K) (by omega) (by unfold m; omega : m ≤ K^3) hm
  have ht : intervals n ≤ (m+1)^3*directed S * intervals L := by
    have hx : intervals n ≤ intervals m * intervals L := by
      have := split_count lmCap m L
      rw [show m+L = n by unfold m; omega] at this
      exact this
    exact hx.trans (Nat.mul_le_mul_right _ hd)
  apply le_trans (Nat.cast_le.mpr ht)
  push_cast
  have hp : (m:ℝ)+1 ≤ (K:ℝ)^4 := by
    have hj : (m:ℝ) ≤ (K:ℝ)^3 := by exact_mod_cast (show m ≤ K^3 by unfold m; omega)
    nlinarith [mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ (K:ℝ)^3)]
  have hu : ((m:ℝ)+1)^3 ≤ exp (scale K/4) := (pow_le_pow_left₀ (by positivity) hp 3).trans ho
  have hv : (intervals L:ℝ) ≤ exp (scale K/4) :=
    (log_le_iff_le_exp (Deletion.positive_count L lmCap)).mp hc
  rw [mul_comm _ (directed S:ℝ),mul_assoc,show scale (layer 1 n)/2 = scale K/4 + scale K/4 by
    unfold K; ring,exp_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hu hv (by positivity) (by positivity)) (by positivity)

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.comparison
