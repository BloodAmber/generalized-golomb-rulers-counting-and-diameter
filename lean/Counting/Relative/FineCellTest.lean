import Counting.Relative.FineTiltRatio

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology Classical
open LMScale (base base_large base_pow)
open Layers Marks MarkTilt
variable {K n H m S R : ℕ} {c d ε v : ℝ} {E : Set ℝ}

variable {r : ℕ}

def cellLog (n r H : ℕ) (q : ℚ) :=
  let K := layer 1 n
  mainTerm 1 K + coeff K q (depthAt n r)*loss K - H*(log K/6)

abbrev Reading := ℕ → ℕ → ℕ → ℕ → ℚ → ℝ

def cellMargin : Reading := fun n r S H q =>
  log (short H (r+1) S) - (cellLog n r H q + 2*scale (layer 1 n))

def precise (f : Reading) :=
  ∀ᶠ n in atTop, ∀ r S H q, grid (layer 1 n) H q → 0 < short H (r+1) S →
    |f n r S H q - cellMargin n r S H q| ≤ 1

lemma exact_reading : precise cellMargin :=
  Eventually.of_forall fun _ _ _ _ _ _ _ => by simp

def certified (f : Reading) (n r S H : ℕ) :=
  0 < short H (r+1) S ∧ ∃ q, grid (layer 1 n) H q ∧ 1 ≤ f n r S H q

def cellStop (f : Reading) (n r S : ℕ) :=
  if h : ∃ H ≤ n, certified f n r S H then Nat.find h else n

variable {f : Reading}

lemma cell_safe (hf : precise f) :
    ∀ᶠ n in atTop, ∀ r S, S < n → 0 < LMTransfer.N (r+1) S → ∀ H, certified f n r S H →
      (short H (r+1) S:ℝ)-LMTransfer.N (r+1) S ≤
        LMTransfer.N (r+1) S * exp (-scale (layer 1 n)) := by
  have hh := layer_limit one_pos
  filter_upwards [hf,hh.eventually control,
    (large_scale.comp hh).eventually (eventually_ge_atTop (log 2))] with n hu hc hs
  intro r S hS hN H ht
  obtain ⟨ht,q,hq,h1⟩ := ht
  let K := layer 1 n
  have hm : 0 ≤ cellMargin n r S H q := by linarith [(abs_le.mp (hu r S H q hq ht)).2]
  obtain ⟨_,_,R,hR,h,h4,hH⟩ := hq
  have hn := (layer_bracket one_pos n).2
  rw [one_mul] at hn
  have hb := tilt_span h hR hc h4 hn hH hS.le ((in_support (show 0 < cell false (r+1) S from hN)).trans_lt hS)
  let x := exp (-scale K)
  have hx : 0 < x := exp_pos _
  have hp : 0 < (short H (r+1) S:ℝ) := Nat.cast_pos.mpr ht
  have hhalf : x ≤ 1/2 := by
    rw [show x = (exp (scale K))⁻¹ from exp_neg _,one_div]
    exact inv_anti₀ (by norm_num) ((log_le_iff_le_exp (by norm_num)).mp hs)
  have he : (short H (r+1) S:ℝ) - LMTransfer.N (r+1) S ≤ short H (r+1) S*x^2 := by
    apply hb.trans
    rw [← exp_log hp,show x^2 = exp (-scale K + -scale K) by rw [exp_add,sq],← exp_add,exp_le_exp]
    change 0 ≤ log (short H (r+1) S) - (cellLog n r H q + 2*scale K) at hm
    change cellLog n r H q ≤ _
    linarith
  change _ ≤ _ * x
  have hd := mul_le_mul_of_nonneg_left hhalf (mul_nonneg hp.le hx.le)
  linarith only [he,hd,mul_le_mul_of_nonneg_right he hx.le,
    mul_le_mul_of_nonneg_left hhalf (mul_nonneg hp.le (sq_nonneg x)),
    show 0 ≤ (short H (r+1) S:ℝ)*x by positivity]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.cell_safe
