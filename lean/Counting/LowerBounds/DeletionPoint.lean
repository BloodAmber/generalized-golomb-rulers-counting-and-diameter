import Counting.LowerBounds.DeletionSlice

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

def localRate (n : ℕ) (f : ℕ → ℕ) (m : ℕ) :=
  (log (fixed n f m).card - mainTerm 1 (layer 1 n))/size (layer 1 n)

lemma slice_pos {j : ℕ} (hp : 0 < (fixed n f (j+distance f g n)).card) :
    0 < (fixed n g j).card := by
  have h := hp.trans_le (slice_le f g n j)
  exact Nat.pos_of_mul_pos_right h

lemma log_slice (f g : ℕ → ℕ) :
    ∀ᶠ n in atTop, ∀ j, 0 < (fixed n f (j+distance f g n)).card →
      localRate n f (j+distance f g n) ≤ localRate n g j +
        4*((distance f g n:ℝ)/widthAt n) := by
  filter_upwards [(layer_limit one_pos).eventually positive,
    (layer_limit one_pos).eventually (eventually_ge_atTop 4)] with n hp hk
  intro j hj
  let K := layer 1 n
  have h1 : 0 < (K:ℝ) := hp.1
  have h2 : 0 < log K := hp.2
  have h3 : 0 < size K := div_pos (sq_pos_of_pos h1) h2
  have hn := (layer_bracket one_pos n).2
  rw [one_mul] at hn
  have ht := log_size (Nat.ofNat_le_cast.mpr hk) hn
  have hs : 0 < ((fixed n g j).card:ℝ) := Nat.cast_pos.mpr (slice_pos hj)
  have hu := log_le_log (Nat.cast_pos.mpr hj : 0 < ((fixed n f (j+distance f g n)).card:ℝ))
    (Nat.cast_le.mpr (slice_le f g n j))
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,log_mul hs.ne' (by positivity),
    log_pow] at hu
  have he : 4*((distance f g n:ℝ)/widthAt n)*size K = distance f g n*(4*log K) := by
    change 4*((distance f g n:ℝ)/((K:ℝ)*unit 2 K))*size K = _
    unfold unit size
    field_simp
    ring
  unfold localRate
  rw [div_le_iff₀ h3,add_mul,div_mul_cancel₀ _ h3.ne',he]
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (distance f g n))]

end RulerInterval.Deletion
#print axioms RulerInterval.Deletion.log_slice
