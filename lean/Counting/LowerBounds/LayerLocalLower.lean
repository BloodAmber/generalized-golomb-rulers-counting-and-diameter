import Counting.LowerBounds.LayerRescale

noncomputable section
namespace RulerInterval.Layers.Scale
open Finset Real Filter
open scoped Topology
variable {a b : ℝ} {N K : ℕ} {q : ℕ → ℝ}

open Greedy
variable {m : ℕ → ℕ} {d t : ℝ}

def gapDeficit (K m : ℕ) := ((K:ℝ)^2/2-m)/((K:ℝ)*unit 2 K)

def level (n m : ℕ) :=
  let K := layer 1 n
  (log (countAt n m) - mainTerm 1 K)/((K:ℝ)^2/log K)

theorem local_lower (hd : 0 < d)
    (hm : Tendsto (fun n => gapDeficit (layer 1 n) (m n)) atTop (𝓝 d))
    (ht : t < 2*√(π^2/6)*√d-d) :
    ∀ᶠ n in atTop, t < level n (m n) := by
  obtain ⟨N,q,a,hn,h,ha,hD,he⟩ := rescale hd (show t+d < 2*√(π^2/6)*√d by linarith)
  have hpos : 0 ≤ spread N q := sum_nonneg fun i hi =>
    mul_nonneg (by positivity) (h.pos _ (mem_range.mp hi)).le
  obtain ⟨b,hb,hb'⟩ := exists_between (show 2*a^2*spread N q < a^2*spread N q+d by linarith)
  have h0 : 0 ≤ b := le_trans (by positivity) hb.le
  have hh := layer_limit one_pos
  have hx := hm.add ((reserve_limit ha.le h0 (spread N q) (q (N-1))).comp hh)
  have hy := ((profit_limit ha h0 hn (ent N q)).comp hh).sub hm
  filter_upwards [hh.eventually positive,hh.eventually (construct_both ha h0 hn h hb),
    hx.eventually (lt_mem_nhds (show 0 < d+(a^2*spread N q-b) by linarith)),
    hy.eventually (lt_mem_nhds (show t < 2*a*ent N q-d by linarith))] with n hp hf hr hu
  let K := layer 1 n
  have hk : 0 < (K:ℝ) := hp.1
  have hl : 0 < log K := hp.2
  let X := (K:ℝ)*unit 2 K
  let Y := (K:ℝ)^2/log K
  have hX : 0 < X := by unfold X unit; positivity
  have hY : 0 < Y := by unfold Y; positivity
  let v := reserve a b (spread N q) (q (N-1)) K
  let w := profit N a b (ent N q) K
  change 0 < ((K:ℝ)^2/2-m n)/X + v/X at hr
  rw [← add_div,lt_div_iff₀ hX] at hr
  obtain ⟨h1,h2⟩ := layer_bracket one_pos n
  rw [one_mul] at h1 h2
  have h3 := (hf n h1 h2).2 (m n) (show (m n:ℝ) ≤ (K:ℝ)^2/2+v by linarith)
  change t < w/((K:ℝ)*unit 1 K) - ((K:ℝ)^2/2-m n)/X at hu
  have h4 : (K:ℝ)*unit 1 K = Y := by unfold unit Y; ring
  have h5 : X = Y/log K := by unfold X Y unit; ring
  rw [h4,h5,div_div_eq_mul_div ((K:ℝ)^2/2-m n) Y,← sub_div,lt_div_iff₀ hY] at hu
  change t < (log (countAt n (m n)) - mainTerm 1 K)/Y
  rw [lt_div_iff₀ hY]
  change mainTerm 1 K + ((m n:ℝ)-(K:ℝ)^2/2)*log K+w ≤ _ at h3
  linarith

end RulerInterval.Layers.Scale
#print axioms RulerInterval.Layers.Scale.local_lower
