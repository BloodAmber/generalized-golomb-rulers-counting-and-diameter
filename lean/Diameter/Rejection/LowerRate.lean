import Diameter.Rejection.ComplementTail
import Diameter.Rejection.TrialCounts

open Adjacency Real Filter
namespace Sharpness
noncomputable section

theorem rate_parameters {a C : ℝ} (ha : 0 < a) (hc : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ K : ℕ in atTop,
      ∀ (W : ℝ) (M N r : ℕ), 0 ≤ W → (M:ℝ) ≤ C*K*W → N ≤ M →
        (K:ℝ)/13*(a*W) ≤ N → (r:ℝ) ≤ C*W →
      ∃ q s : ℝ, 0 ≤ q ∧ q ≤ 1/2 ∧ 0 < s ∧ s ≤ 1 ∧ r ≤ N ∧
        s*r ≤ q*N ∧ q*M ≤ a*W ∧ -(D*W) ≤ r*log s - 2*q*N := by
  let b := a/C
  have hb : 0 < b := by unfold b; positivity
  let s := min 1 (b*a/(13*C))
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1 := min_le_left _ _
  have hlog := log_nonpos hs.le hs'
  let D := 2*a-C*log s
  refine ⟨D,by unfold D; linarith [mul_nonpos_of_nonneg_of_nonpos hc.le hlog],?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (max (2*b) (b/s)))] with K hK
  change max (2*b) (b/s) ≤ (K:ℝ) at hK
  obtain ⟨h1,h2⟩ := max_le_iff.mp hK
  have hk : 0 < (K:ℝ) := by linarith
  let q := b/K
  have hq : 0 < q := by unfold q; positivity
  have he : q*K = b := div_mul_cancel₀ _ hk.ne'
  have hqs : q ≤ s := (div_le_iff₀ hk).mpr (by linarith [(div_le_iff₀ hs).mp h2])
  intro W M N r hw hm hn hn' hr
  have hu : q*M ≤ a*W := calc
    _ ≤ q*(C*K*W) := mul_le_mul_of_nonneg_left hm hq.le
    _ = b*C*W := by rw [← he]; ring
    _ = _ := by rw [show b*C = a from div_mul_cancel₀ _ hc.ne']
  have hl : s*r ≤ q*N := calc
    _ ≤ s*(C*W) := mul_le_mul_of_nonneg_left hr hs.le
    _ ≤ b*a/(13*C)*(C*W) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = q*(K/13*(a*W)) := by rw [← he]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn' hq.le
  have hnr : (r:ℝ) ≤ N := le_of_mul_le_mul_left
    (hl.trans (mul_le_mul_of_nonneg_right hqs (Nat.cast_nonneg N))) hs
  refine ⟨q,s,hq.le,(div_le_iff₀ hk).mpr (by linarith),hs,hs',by exact_mod_cast hnr,hl,hu,?_⟩
  have hm' := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn : (N:ℝ) ≤ M) hq.le).trans hu
  unfold D
  linarith [mul_le_mul_of_nonpos_right hr hlog]

theorem many_lower {f : ℕ → ℕ} {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Superlinear.Growth f p c) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ K : ℕ in atTop,
      let L := validWords (K+1) (inventoryList f K)
      (L.length:ℝ)*exp (-(D*(K:ℝ)^p)) ≤ ((L.filter (many (K+1) (f (K+1)+1))).length:ℝ) := by
  obtain ⟨a,ha,ha'⟩ := complement_gap hp hc hf
  obtain ⟨C,hc',hc''⟩ := trial_counts hp hc hf
  obtain ⟨D,hD,hd⟩ := rate_parameters ha hc'
  refine ⟨D,hD,?_⟩
  filter_upwards [ha',hc'',hd,eventually_ge_atTop 156] with K hgap hcnt hrate hk
  intro L
  have htr := trial_lower (f:=f) hk (by positivity : 0 ≤ a*(K:ℝ)^p)
    (fun i hi => (hgap i hi).1)
  obtain ⟨q,s,hq,hq',hs,hs',hr,hqr,hm,he⟩ :=
    hrate _ _ _ _ (by positivity) hcnt.1 (List.countP_le_length) htr hcnt.2
  apply le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (Nat.cast_nonneg L.length))
  refine complement_tail (inventoryList_sorted f K) hq hq' hs hs' hr hqr ?_
  intro i hi hact
  have hmid : middle K i := by unfold middle; exact of_decide_eq_true hact
  have hg := (hgap i hmid).2
  obtain ⟨hil,hir⟩ := mem_inventoryList_le _ hi
  have hh := hmid.2
  rw [inventoryList_count,inventoryList_count,if_pos ⟨hil,hir⟩,if_pos (by constructor <;> omega)]
  exact ⟨by omega,by linarith⟩

end
end Sharpness
#print axioms Sharpness.many_lower
