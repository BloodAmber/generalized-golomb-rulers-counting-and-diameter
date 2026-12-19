import Counting.LowerBounds.DeletionBudget

noncomputable section
namespace RulerInterval.Deletion
open Finset Real Filter
open scoped Topology
variable {A B : Finset ℕ} {x d n : ℕ} {f g : ℕ → ℕ}

open Layers.Scale
variable {K : ℕ} {ε : ℝ}

lemma positive_count (n : ℕ) (f : ℕ → ℕ) : 0 < ((sets n f).card:ℝ) := by
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨∅,valid.mpr ⟨empty_subset _,by simp [hits,starts]⟩⟩)

theorem log_comparison (hf : Near f) (hg : Near g) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, let K := layer 1 n
      log (sets n f).card ≤ log (sets n g).card + 64*ε*((K:ℝ)^2/log K) := by
  have hh := layer_limit one_pos
  filter_upwards [hh.eventually (size_bounds hf),hh.eventually (long_control hf hg he),
    hh.eventually positive,hh.eventually (budget he),hh.eventually (eventually_ge_atTop 4)]
    with n hs hl hk hb hk'
  let K := layer 1 n
  have hn := (layer_bracket one_pos n).2
  rw [one_mul] at hn
  have hp : 0 < (K:ℝ) := hk.1
  have hy : 0 < log K := hk.2
  have hx : 0 < unit 2 K := by unfold unit; positivity
  have hu := log_size (Nat.ofNat_le_cast.mpr hk') hn
  have ht := comparison (by positivity) (hs.2 n hn) (by positivity : 0 < unit 2 K/4)
    (fun d hd => (hl d hd).1) (fun d hd => (hl d hd).2)
    ((add_le_add_right hu _).trans hb.1)
  have hm := log_le_log (positive_count n f) (Nat.cast_le.mpr ht)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    log_mul (positive_count n g).ne' (by positivity),log_pow] at hm
  apply hm.trans
  apply add_le_add_left
  rw [Nat.cast_add,Nat.cast_sum]
  have hc := (add_le_add_right hs.1 (rounds ε K:ℝ)).trans hb.2
  apply (mul_le_mul hc hu (log_nonneg (by simp)) (by positivity)).trans
  change 16*ε*K*unit 2 K*(4*log K) ≤ 64*ε*((K:ℝ)^2/log K)
  exact le_of_eq (by unfold unit; field_simp; ring)

end RulerInterval.Deletion
#print axioms RulerInterval.Deletion.log_comparison
