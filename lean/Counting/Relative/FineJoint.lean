import Counting.Relative.FineJointCost

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology
variable {K n H m S L D : ℕ}
open Layers Marks
open scoped Classical

variable {r : ℕ → ℕ} {d ε : ℝ}

lemma shifted_size (hm : Tendsto (fun n => gapDeficit (layer 1 n) (r n)) atTop (𝓝 d))
    {j : ℕ → ℕ} (hj : Tendsto (fun K => (j K:ℝ)/((K:ℝ)*unit 2 K)) atTop (𝓝 0)) :
    Tendsto (fun n => gapDeficit (layer 1 n) (r n+j (layer 1 n))) atTop (𝓝 d) := by
  have h := hm.sub (hj.comp (layer_limit one_pos))
  rw [sub_zero] at h
  apply h.congr
  intro n
  simp only [Function.comp_apply,gapDeficit,Nat.cast_add,← sub_div,sub_sub]

theorem joint (hd : 0 < d)
    (hm : Tendsto (fun n => gapDeficit (layer 1 n) (r n)) atTop (𝓝 d)) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ S, nearEnd n S → ∀ x, atSize (r n+1) S x →
      0 < x ∧ |score n x - (2*√(π^2/6)*√d-d)| < ε := by
  have hh := layer_limit one_pos
  have hb := shifted_size hm (j:=buffer) buffer_limit
  have hu := shifted_size hm (j:=fun _ => 1) (by simpa using MarkTilt.extra)
  have hlo := (MarkTilt.fixed_marks hd hb).sub (penalty_limit.comp hh)
  rw [sub_zero] at hlo
  let v := 2*√(π^2/6)*√d-d
  filter_upwards [joint_bounds,hm.eventually (lt_mem_nhds hd),local_positive hd hb,
    hlo.eventually (lt_mem_nhds (show v-ε < v by linarith)),
    (MarkTilt.fixed_marks hd hu).eventually (gt_mem_nhds (show v < v+ε by linarith)),
    hh.eventually (eventually_ge_atTop 4),hh.eventually Layers.Scale.positive,
    eventually_ge_atTop 1] with n h h0 hp h1 h2 hk hl hn
  intro S hs x hx
  let K := layer 1 n
  obtain ⟨h3,h4⟩ := h S hs (r n) h0
  obtain ⟨hx1,hx2⟩ := size_bracket hx
  have ht : (Layers.slice n (r n+buffer K)).card ≤ x*(n+1)^(buffer K+3) := by
    apply h3.trans
    have h5 : LMTransfer.N (r n+1) S ≤ (n+1)*x :=
      hx2.trans (Nat.mul_le_mul_right x (by omega))
    apply (Nat.mul_le_mul_right _ h5).trans
    rw [show buffer K+3 = buffer K+2+1 by omega,pow_succ]
    exact le_of_eq (by ring)
  obtain ⟨hpos,hcost⟩ := cost_of_deletion (Nat.ofNat_le_cast.mpr hk)
    (Nat.zero_lt_one.trans hp.1) ht
  refine ⟨hpos,abs_lt.mpr ⟨?_,?_⟩⟩
  · change v-ε < score n (Layers.slice n (r n+buffer K)).card - penalty K at h1
    change -ε < score n x - v
    linarith only [h1,hcost]
  have hlog := log_le_log (Nat.cast_pos.mpr hpos : 0 < (x:ℝ)) (Nat.cast_le.mpr (hx1.trans h4))
  have hs' : 0 < loss K := div_pos (sq_pos_of_pos hl.1) hl.2
  have hle : score n x ≤ score n (Layers.slice n (r n+1)).card :=
    div_le_div_of_nonneg_right (sub_le_sub hlog le_rfl) hs'.le
  change score n (Layers.slice n (r n+1)).card < v+ε at h2
  change score n x - v < ε
  linarith only [h2,hle]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.joint
