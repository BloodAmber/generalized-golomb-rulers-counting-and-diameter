import Counting.Relative.FineJointBounds

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology
variable {K n H m S L D : ℕ}
open Layers Marks
open scoped Classical

def penalty (K : ℕ) := 4*(((buffer K:ℝ)+3)/((K:ℝ)*unit 2 K))

lemma penalty_limit : Tendsto penalty atTop (𝓝 0) := by
  have h := (buffer_limit.add (MarkTilt.extra.const_mul 3)).const_mul 4
  rw [mul_zero,add_zero,mul_zero] at h
  exact h.congr fun K => by rw [penalty,add_div,div_eq_mul_inv (3:ℝ)]

def score (n x : ℕ) := (log x-mainTerm 1 (layer 1 n))/loss (layer 1 n)

lemma cost_of_deletion {x y : ℕ} (hk : 4 ≤ (layer 1 n:ℝ)) (hx : 0 < x)
    (h : x ≤ y*(n+1)^(buffer (layer 1 n)+3)) :
    0 < y ∧ score n x - penalty (layer 1 n) ≤ score n y := by
  have hy := Nat.pos_of_mul_pos_right (hx.trans_le h)
  refine ⟨hy,?_⟩
  let K := layer 1 n
  have hp : 0 < (K:ℝ) := by unfold K; linarith
  have hl : 0 < log K := log_pos (by unfold K; linarith)
  have hs : 0 < loss K := div_pos (sq_pos_of_pos hp) hl
  have hn := (layer_bracket one_pos n).2
  rw [one_mul] at hn
  have ht := Deletion.log_size hk hn
  have hu := log_le_log (Nat.cast_pos.mpr hx : 0 < (x:ℝ)) (Nat.cast_le.mpr h)
  push_cast at hu
  rw [log_mul (by positivity) (by positivity),log_pow] at hu
  push_cast at hu
  have he : penalty K * loss K = ((buffer K:ℝ)+3)*(4*log K) := by
    unfold penalty unit loss
    field_simp
    ring
  unfold score
  rw [sub_le_iff_le_add,div_le_iff₀ hs,add_mul,div_mul_cancel₀ _ hs.ne',he]
  linarith only [hu,mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (buffer K:ℝ)+3)]

def atSize (m S x : ℕ) := x = LMTransfer.N m S ∨ x = (classesAt m S).card

lemma size_bracket {x : ℕ} (hx : atSize m S x) :
    x ≤ LMTransfer.N m S ∧ LMTransfer.N m S ≤ 2*x := by
  rcases hx with rfl|rfl
  · omega
  constructor
  · rw [LMTransfer.size]
    exact card_image_le
  · exact (Nat.le_add_right _ _).trans_eq (LMTransfer.orbit_size m S)

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.cost_of_deletion
#print axioms RulerInterval.Relative.Fine.penalty_limit
