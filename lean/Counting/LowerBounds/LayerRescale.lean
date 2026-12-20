import Counting.LowerBounds.LayerThird

noncomputable section
namespace RulerInterval.Layers.Scale
open Finset Real Filter
open scoped Topology
variable {a b : ℝ} {N K : ℕ} {q : ℕ → ℝ}

lemma ent_grid {z : ℝ} (hz : 0 < z) (hu : z < π^2/6) :
    ∃ N : ℕ, ∃ q : ℕ → ℝ, 0 < N ∧ Tail N q ∧ 0 < spread N q ∧
      √z*√(spread N q) < ent N q := by
  obtain ⟨a,ha,hs⟩ := ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and
    (grid_lower hu)).exists
  obtain ⟨N,hn,hN⟩ := ((eventually_gt_atTop 0).and hs).exists
  let q := gridTail N a
  have h : Tail N q := grid_tail ha.le
  have hp : 0 < spread N q := by
    unfold spread
    apply sum_pos
    · intro i hi
      exact mul_pos (by positivity) (h.pos _ (mem_range.mp hi))
    exact ⟨0,mem_range.mpr hn⟩
  refine ⟨N,q,hn,h,hp,?_⟩
  have hv : z < 2*a*ent N q - a^2*spread N q := hN
  have hw := sq_nonneg (√z-a*√(spread N q))
  rw [sub_sq,mul_pow,Real.sq_sqrt hz.le,Real.sq_sqrt hp.le] at hw
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*a)
  linarith

theorem rescale {d t : ℝ} (hd : 0 < d) (ht : t < 2*√(π^2/6)*√d) :
    ∃ N : ℕ, ∃ q : ℕ → ℝ, ∃ a : ℝ, 0 < N ∧ Tail N q ∧ 0 < a ∧
      a^2*spread N q < d ∧ t < 2*a*ent N q := by
  have hc : Continuous (fun e : ℝ => 2*√(π^2/6-e)*√(d-e)) := by fun_prop
  have he : t < 2*√(π^2/6-(0:ℝ))*√(d-0) := by simpa using ht
  have hp : 0 < π^2/6 := by positivity
  obtain ⟨e,he1,he2,he3,he4⟩ := ((show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).and
    (((eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds).and
    (((eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds).and
    ((hc.continuousWithinAt (s:=Set.Ioi 0)).eventually (lt_mem_nhds he))))).exists
  obtain ⟨N,q,hn,h,hD,hH⟩ := ent_grid (sub_pos.mpr he3) (sub_lt_self _ he1)
  have hx := sub_pos.mpr he2
  let a := √(d-e)/√(spread N q)
  have ha : 0 < a := by unfold a; positivity
  have hq : a*√(spread N q) = √(d-e) := div_mul_cancel₀ _ (by positivity)
  refine ⟨N,q,a,hn,h,ha,?_,?_⟩
  · have hw := congrArg (fun x : ℝ => x^2) hq
    dsimp only at hw
    rw [mul_pow,Real.sq_sqrt hD.le,Real.sq_sqrt hx.le] at hw
    linarith
  · rw [← hq] at he4
    linarith [mul_lt_mul_of_pos_left hH ha]

end RulerInterval.Layers.Scale
#print axioms RulerInterval.Layers.Scale.rescale
