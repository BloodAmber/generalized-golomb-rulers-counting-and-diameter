import Counting.Relative.MirrorCache

namespace RulerInterval.Relative
open Greedy Finset Real Filter Topology LMTransfer

def mirrorTable (h S : ℕ) := ∑ r ∈ range (S+1), mirrorDP h r S []

lemma shortPal_spec (h m S : ℕ) (p : List ℕ) :
    p ∈ shortPal h m S ↔ p.length = m ∧ p.sum = S ∧
    (∀ x ∈ p, 0 < x) ∧ p.reverse = p ∧ legalTo h p := by
  simp only [shortPal,mem_filter,partialWords,short_words,test,legalTo]
  tauto

theorem table_eq (h S : ℕ) : mirrorTable h S = shortSym h S := by
  have he : (range (S+1)).biUnion (fun r => frames h r S []) =
      (range (S+1)).biUnion (fun m => shortPal h m S) := by
    ext p
    simp only [mem_biUnion,mem_range,mem_frames,shortPal_spec,around,List.reverse_nil,
      List.nil_append,List.append_nil]
    constructor
    · rintro ⟨r,_,_,hs,hp,hv⟩
      have := length_le hp
      exact ⟨p.length,by omega,rfl,hs,hp,hv⟩
    · rintro ⟨m,hm,hl,hs,hp,hv⟩
      exact ⟨p.length/2,by omega,rfl,hs,hp,hv⟩
  have hc := congrArg Finset.card he
  rw [card_biUnion,card_biUnion] at hc
  · simpa only [mirrorTable,shortSym,dp_count] using hc
  all_goals
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hp hq
    simp only [mem_frames,shortPal_spec] at hp hq
    exact hij (hp.1.symm.trans hq.1)

theorem table_rate : ∀ᶠ S : ℕ in atTop, let K := spanIndex S;
    let ratio := (mirrorTable (8*horizon K) S:ℝ) / symmetric S
    1 ≤ ratio ∧ ratio ≤ 1 + exp (-(292*loss K)) := by
  simpa only [table_eq] using mirror_relative

theorem table_limit :
    Tendsto (fun S => (mirrorTable (8*horizon (spanIndex S)) S:ℝ) / symmetric S)
      atTop (𝓝 1) := by
  simpa only [table_eq] using mirror_limit

theorem mirror_budget {K : ℕ} (hk : 30 ≤ K) (hl : 12000000 ≤ log K) :
    (budget (8*horizon K):ℝ) ≤ exp (80000*loss K) := by
  let H := 8*horizon K
  obtain ⟨_,_,hb,hu⟩ := horizon_bounds hk hl
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  have hi : (H:ℝ)+1 ≤ (K:ℝ)^3 := by
    unfold H
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hk' (sq_nonneg (K:ℝ))]
  have ht := log_le_log (by positivity : 0 < (H:ℝ)+1) hi
  rw [log_pow] at ht
  norm_num at ht
  change (↑(2^(H+1)*(H+1)^(H+1) : ℕ) : ℝ) ≤ _
  push_cast
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_exp]
  push_cast
  have h2 : log 2 ≤ log K := log_le_log (by norm_num) (by linarith)
  have ha := mul_le_mul_of_nonneg_left (add_le_add h2 ht)
    (by positivity : 0 ≤ (H:ℝ)+1)
  unfold H at *
  push_cast at *
  linarith [(loss_bounds hk hl).2.1]

end RulerInterval.Relative
#print axioms RulerInterval.Relative.table_rate
#print axioms RulerInterval.Relative.table_limit
#print axioms RulerInterval.Relative.mirror_budget
