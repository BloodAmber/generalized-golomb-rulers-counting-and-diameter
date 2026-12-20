import Counting.LowerBounds.CriticalLift
import Counting.LowerBounds.LayerLocalLower

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers Layers.Scale
open scoped Topology
variable {a b D p r s t : ℝ} {N K n : ℕ} {f : ℕ → ℕ} {q : ℕ → ℝ}
open MarkTilt
variable {d : ℝ} {m : ℕ → ℕ}

lemma shifted_deficit (hb : 0 ≤ b)
    (hm : Tendsto (fun n => gapDeficit (layer 1 n) (m n)) atTop (𝓝 d)) :
    Tendsto (fun n => gapDeficit (raised b (layer 1 n)) (m n)) atTop (𝓝 (d+b)) := by
  have hh := layer_limit one_pos
  have hx := (shift_limit hb).mul (((raised_ratio hb).add_const 1).div_const 2)
  have hy := ((raised_log hb).pow 2).div ((raised_ratio hb).pow 2) (by norm_num)
  have ht := (hm.add (hx.comp hh)).mul (hy.comp hh)
  norm_num at ht
  apply ht.congr'
  filter_upwards [hh.eventually positive,hh.eventually ((raised_top b).eventually positive)]
    with n hk hj
  let K := layer 1 n
  let J := raised b K
  have hp : 0 < (K:ℝ) := hk.1
  have hl : 0 < log K := hk.2
  have hx : 0 < (J:ℝ) := hj.1
  have hy : 0 < log J := hj.2
  have he : (shift b K:ℝ) = J-(K:ℝ) := by rw [show (J:ℝ) = K+(shift b K:ℝ) from Nat.cast_add _ _]; ring
  change (gapDeficit K (m n)+(shift b K:ℝ)/unit 2 K*(((J:ℝ)/K+1)/2)) *
    ((log J/log K)^2/((J:ℝ)/K)^2) = gapDeficit J (m n)
  rw [he]
  unfold gapDeficit unit
  field_simp
  ring

end RulerInterval.Critical
#print axioms RulerInterval.Critical.shifted_deficit
