import Counting.Relative.FineMargin

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology
variable {K n H m S : ℕ}

open scoped Classical

def accept (q : ℕ → ℕ → ℝ) (n H : ℕ) :=
  2*(6*layer 1 n) ≤ H ∧ 1 ≤ q n H

def stop (q : ℕ → ℕ → ℝ) (n : ℕ) :=
  if h : ∃ H, accept q n H then Nat.find h else n

def accurate (q : ℕ → ℕ → ℝ) :=
  ∀ᶠ n in atTop, ∀ H, 2*(6*layer 1 n) ≤ H → |q n H-margin n H| ≤ 1

variable {q : ℕ → ℕ → ℝ}

theorem choice_bound (hq : accurate q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, accept q n (stop q n) ∧ (stop q n:ℝ)+1 ≤ ε*scale (layer 1 n) := by
  filter_upwards [hq,pass (half_pos he),
    (large_scale.comp (layer_limit one_pos)).eventually (eventually_ge_atTop (4/ε))]
    with n hu hp hs
  let K := layer 1 n
  change 4/ε ≤ scale K at hs
  have h0 : 0 < scale K := lt_of_lt_of_le (by positivity) hs
  let J := ⌈ε/2*scale K⌉₊
  obtain ⟨hj,hm⟩ := hp J (Nat.le_ceil _)
  have ha : accept q n J := ⟨hj,by linarith [(abs_le.mp (hu J hj)).1]⟩
  have hx : ∃ H, accept q n H := ⟨J,ha⟩
  rw [stop,dif_pos hx]
  refine ⟨Nat.find_spec hx,?_⟩
  have hl : (Nat.find hx:ℝ) ≤ J := Nat.cast_le.mpr (Nat.find_min' hx ha)
  have hb : (J:ℝ) < ε/2*scale K+1 := Nat.ceil_lt_add_one (by positivity)
  change (Nat.find hx:ℝ)+1 ≤ ε*scale K
  linarith [(div_le_iff₀ he).mp hs]

theorem relative (hq : accurate q) :
    ∀ᶠ n in atTop, 1 ≤ (total (stop q n) n:ℝ)/(sets n lmCap).card ∧
      (total (stop q n) n:ℝ)/(sets n lmCap).card ≤ 1+exp (-scale (layer 1 n)) := by
  filter_upwards [hq,choice_bound hq one_pos,reliable] with n hu h hr
  apply hr _ h.1.1
  linarith [h.1.2,(abs_le.mp (hu _ h.1.1)).2]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.choice_bound
#print axioms RulerInterval.Relative.Fine.relative
