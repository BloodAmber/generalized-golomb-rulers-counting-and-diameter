import Counting.LowerBounds.CriticalShift
import Counting.LowerBounds.CriticalConstruct
import Counting.LowerBounds.CriticalExpense
import Counting.LowerBounds.LayerRescale

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers Layers.Scale
open scoped Topology
variable {a b D p r s t : ℝ} {N K n : ℕ} {f : ℕ → ℕ} {q : ℕ → ℝ}
open MarkTilt
variable {d : ℝ} {m : ℕ → ℕ}

lemma Profile.local_lower (hf : Profile f s) (hd : 0 < d+s/6)
    (hm : Tendsto (fun n => gapDeficit (layer 1 n) (m n)) atTop (𝓝 d))
    (ht : t < 2*√(π^2/6)*√(d+s/6)-d) :
    ∀ᶠ n in atTop, mainTerm 1 (layer 1 n)+t*size (layer 1 n) <
      log (countFor (wide f) n (m n)) := by
  obtain ⟨N,q,a,hn,h,ha,hD,he⟩ := rescale hd (show t+d < 2*√(π^2/6)*√(d+s/6) by linarith)
  have hpos : 0 ≤ spread N q := sum_nonneg fun i hi =>
    mul_nonneg (by positivity) (h.pos _ (mem_range.mp hi)).le
  have heq : min s 0 + max s 0 = s := by simp
  let u := -(min s 0)/3
  obtain ⟨r,hr,hr'⟩ := exists_between (show 2*(a^2*spread N q+s/3-d) < s by linarith)
  obtain ⟨b,hb,hb'⟩ := exists_between (show 2*a^2*spread N q+max r 0/3 <
      a^2*spread N q+d+u+r/2 by unfold u; linarith [max_le_max hr'.le (le_refl (0:ℝ))])
  have h0 : 0 ≤ b := le_trans (by positivity) hb.le
  obtain ⟨v,hv,hv'⟩ := exists_between (show t-u < 2*a*ent N q-(d+u) by linarith)
  have hu : 0 ≤ -(min s 0)/3 := by linarith [min_le_right s (0:ℝ)]
  have hfit : ∀ᶠ K : ℕ in atTop, let J := raised (-(min s 0)/3) K
      factor (min r 0) J*((J:ℝ)^3/3) ≤ (K:ℝ)^3/3 := by
    rcases lt_or_ge r 0 with hneg|hpos
    · rw [min_eq_left hneg.le]
      exact fits hu (by linarith [lt_min hr' hneg] : -(min s 0)/3 < -r/3)
    filter_upwards with K
    simp [min_eq_right hpos,min_eq_right (hpos.trans hr'.le),raised,shift,factor]
  have hh := layer_limit one_pos
  have hj := (raised_top u).comp hh
  have hd' := shifted_deficit hu hm
  have hx := hd'.add ((stock_limit ha.le h0 (spread N q) (q (N-1)) r).comp hj)
  have hy := ((adjusted_limit ha h0 hn (ent N q) r).comp hj).sub hd'
  have hg := hf.prescribed hr' ha h0 hn h (scaled_span ha.le h0 hb)
  filter_upwards [hj.eventually positive,hj.eventually hg,hh.eventually hfit,
    hh.eventually (move hu (s:=v) (t:=t) (by change t < u+v; linarith)),
    hx.eventually (lt_mem_nhds (show 0 < d+u+(a^2*spread N q-b+r/2) by linarith)),
    hy.eventually (lt_mem_nhds hv')] with n hp hh' hfit' hmove hres hprofit
  let K := layer 1 n
  let J := raised u K
  have hk : 0 < (J:ℝ) := hp.1
  have hl : 0 < log J := hp.2
  let X := (J:ℝ)*unit 2 J
  let Y := size J
  have hX : 0 < X := by unfold X unit; positivity
  have hY : 0 < Y := by unfold Y size; positivity
  let V := stock a b (spread N q) (q (N-1)) r J
  let w := adjusted N a b (ent N q) r J
  change 0 < ((J:ℝ)^2/2-m n)/X + V/X at hres
  rw [← add_div,lt_div_iff₀ hX] at hres
  obtain ⟨h1,h2⟩ := layer_bracket one_pos n
  rw [one_mul] at h1 h2
  have hu' : (n:ℝ) ≤ ((J:ℝ)+1)^3/3 := by
    have hx : (K:ℝ) ≤ J := Nat.cast_le.mpr (Nat.le_add_right _ _)
    exact h2.trans (by gcongr)
  have h3 := hh' n (le_trans hfit' h1) hu' (m n) (by
    unfold V stock at hres
    change (m n:ℝ) ≤ factor r J*((J:ℝ)^2/2+reserve a b (spread N q) (q (N-1)) J)
    linarith only [hres])
  change v < w/((J:ℝ)*unit 1 J) - ((J:ℝ)^2/2-m n)/X at hprofit
  have h4 : (J:ℝ)*unit 1 J = Y := by unfold unit Y size; ring
  have h5 : X = Y/log J := by unfold X Y unit size; ring
  rw [h4,h5,div_div_eq_mul_div ((J:ℝ)^2/2-m n) Y,← sub_div,lt_div_iff₀ hY] at hprofit
  change mainTerm 1 J + ((m n:ℝ)-(J:ℝ)^2/2)*log J+w ≤ log (countFor (wide f) n (m n)) at h3
  apply hmove.trans
  change mainTerm 1 J+v*Y < _
  linarith only [h3,hprofit]

end RulerInterval.Critical
#print axioms RulerInterval.Critical.Profile.local_lower
