import Counting.LowerBounds.DeletionTypical

noncomputable section
namespace RulerInterval.Deletion
open Finset Real Filter
open scoped Topology
variable {A B : Finset ℕ} {x d n : ℕ} {f g : ℕ → ℕ}

open Layers.Scale
variable {K : ℕ} {ε : ℝ}

open Greedy
variable {m : ℕ → ℕ} {y : ℝ}

open MarkTilt

lemma recording (hf : Near f) (hg : Near g) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)^distance f g n ≤ exp (ε*size (layer 1 n)) := by
  filter_upwards [(layer_limit one_pos).eventually positive,
    (layer_limit one_pos).eventually (eventually_ge_atTop 4),
    distance_bound hf hg (show 0 < ε/64 by positivity)] with n hp hk hh
  have hn := (layer_bracket one_pos n).2
  rw [one_mul] at hn
  have hl := log_size (Nat.ofNat_le_cast.mpr hk) hn
  rw [← log_le_iff_le_exp (by positivity),log_pow]
  apply (mul_le_mul hh hl (log_nonneg (by simp))
    (by have := hp.1; have := hp.2; unfold widthAt unit; positivity)).trans
  obtain ⟨hk,hy⟩ := hp
  unfold widthAt unit size
  exact le_of_eq (by field_simp; ring)

theorem universal_concentration (hf : Near f) (he : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ n : ℕ in atTop,
      ((unusual n f ε).card:ℝ) ≤ 2*(sets n f).card*exp (-v*size (layer 1 n)) := by
  obtain ⟨v,hv,ht⟩ := typical (by positivity : 0 < ε/2)
  have hv' : 0 < v/4 := by positivity
  refine ⟨v/2,by positivity,?_⟩
  filter_upwards [ht,shift_tail hf he,recording hf near_lm hv',recording near_lm hf hv']
    with n hx hs h1 h2
  let s := size (layer 1 n)
  have hb : ((sets n lmCap).card:ℝ) ≤ (sets n f).card*exp (v/4*s) := by
    have h := (Nat.cast_le (α:=ℝ)).mpr (compare (minimal lmCap f n))
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h := (Nat.cast_le (α:=ℝ)).mpr hs
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at h
  apply h.trans
  have hu := hx.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)) (exp_pos _).le)
  apply (mul_le_mul hu h1 (by positivity) (by positivity)).trans
  change 2*((sets n f).card*exp (v/4*s))*exp (-v*s)*exp (v/4*s) ≤
    2*(sets n f).card*exp (-(v/2)*s)
  rw [show -(v/2)*s = v/4*s + -v*s + v/4*s by ring,exp_add,exp_add]
  exact le_of_eq (by ring)

end RulerInterval.Deletion
#print axioms RulerInterval.Deletion.universal_concentration
