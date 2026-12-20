import Counting.LowerBounds.CriticalExpense
import Counting.LowerBounds.CriticalConstruct
import Counting.LowerBounds.CriticalLift
import Counting.Interval.CriticalUpper

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers Layers.Scale
open scoped Topology
variable {a b D p r s t : ℝ} {N K n : ℕ} {f : ℕ → ℕ} {q : ℕ → ℝ}

def value (f : ℕ → ℕ) (n : ℕ) :=
  let K := layer 1 n
  (log (sets n f).card - mainTerm 1 K)/((K:ℝ)^2/log K)

theorem Profile.grid (hf : Profile f s) (hr : r < s)
    (ha : 0 < a) (hb : 0 ≤ b) (hn : 0 < N) (h : Tail N q)
    (hd : 2*a^2*spread N q + max r 0/3 < b)
    (hs' : t < a^2*spread N q - b + r/2 + 2*a*ent N q) :
    ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, factor (min r 0) K*((K:ℝ)^3/3) ≤ n →
      (n:ℝ) ≤ ((K:ℝ)+1)^3/3 → mainTerm 1 K+t*MarkTilt.size K < log (sets n f).card := by
  have hm := (stock_limit ha.le hb (spread N q) (q (N-1)) r).add
    (adjusted_limit ha hb hn (ent N q) r)
  filter_upwards [positive,hf.construct hr ha hb hn h (scaled_span ha.le hb hd),
    hm.eventually (lt_mem_nhds hs')] with K hk hg hu
  intro n h1 h2
  have h3 := hg n h1 h2
  obtain ⟨hK,hL⟩ := hk
  let v := stock a b (spread N q) (q (N-1)) r K
  let w := adjusted N a b (ent N q) r K
  have he : v/((K:ℝ)*unit 2 K)+w/((K:ℝ)*unit 1 K) =
      (v*log K+w)/((K:ℝ)^2/log K) := by
    unfold unit
    field_simp
    ring
  have hm' := (lt_div_iff₀ (by positivity : 0 < (K:ℝ)^2/log K)).mp (lt_of_lt_of_eq hu he)
  unfold MarkTilt.size
  change mainTerm 1 K + v*log K + w ≤ _ at h3
  linarith

theorem Profile.lower (hf : Profile f s)
    (ht : t < π^2/6+s/6) : ∀ᶠ n in atTop, t < value f n := by
  obtain ⟨r,hr,hr'⟩ := exists_between (show 2*(t+s/3-π^2/6) < s by linarith)
  obtain ⟨y,hy,hy'⟩ := exists_between (show t+s/3-r/2 < π^2/6 by linarith)
  obtain ⟨a,ha,hs'⟩ := ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and
    (grid_lower hy')).exists
  obtain ⟨N,hn,hN⟩ := ((eventually_gt_atTop 0).and hs').exists
  let q := gridTail N a
  have h : Tail N q := grid_tail ha.le
  have hq : y < score N a q := hN
  have hp : 0 ≤ spread N q := by
    unfold spread
    exact sum_nonneg fun i hi => mul_nonneg (by positivity) (h.pos _ (mem_range.mp hi)).le
  let b := 2*a^2*spread N q + max s 0/3 + (score N a q - y)/2
  have hd : 2*a^2*spread N q + max r 0/3 < b := by
    unfold b
    linarith [max_le_max hr'.le (le_refl (0:ℝ))]
  have hb : 0 ≤ b := le_trans (by positivity) hd.le
  have hscore : y-max s 0/3 < a^2*spread N q - b + 2*a*ent N q := by
    unfold b
    unfold score at *
    unfold ent
    linarith
  have hg := hf.grid hr' ha hb hn h hd (t:=y-max s 0/3+r/2) (by
    rw [add_right_comm _ (r/2)]
    exact add_lt_add_right hscore _)
  have hh := layer_limit one_pos
  have hu : 0 ≤ -(min s 0)/3 := by linarith [min_le_right s (0:ℝ)]
  have hfit : ∀ᶠ K : ℕ in atTop, let J := raised (-(min s 0)/3) K
      factor (min r 0) J*((J:ℝ)^3/3) ≤ (K:ℝ)^3/3 := by
    rcases lt_or_ge r 0 with hneg|hpos
    · rw [min_eq_left hneg.le]
      exact fits hu (by linarith [lt_min hr' hneg] : -(min s 0)/3 < -r/3)
    filter_upwards with K
    simp [min_eq_right hpos,min_eq_right (hpos.trans hr'.le),raised,shift,factor]
  have he : min s 0 + max s 0 = s := by
    simp
  filter_upwards [hh.eventually positive,hh.eventually hfit,
    hh.eventually (move hu (s:=y-max s 0/3+r/2) (t:=t) (by linarith)),
    hh.eventually ((raised_top (-(min s 0)/3)).eventually hg)] with n hk hl hm hK
  obtain ⟨h1,h2⟩ := layer_bracket one_pos n
  rw [one_mul] at h1 h2
  let K := layer 1 n
  let J := raised (-(min s 0)/3) K
  have hu' : (n:ℝ) ≤ ((J:ℝ)+1)^3/3 := by
    have hx : (K:ℝ) ≤ J := Nat.cast_le.mpr (Nat.le_add_right _ _)
    exact h2.trans (by gcongr)
  have h3 := hm.trans (hK n (le_trans hl h1) hu')
  have h4 : 0 < MarkTilt.size K := div_pos (sq_pos_of_pos hk.1) hk.2
  exact (lt_div_iff₀ h4).mpr (by linarith only [h3])

end RulerInterval.Critical
#print axioms RulerInterval.Critical.Profile.lower
