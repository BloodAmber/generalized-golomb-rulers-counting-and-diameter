import Counting.Complements.SignedWindow
import Counting.Relative.ShorterOptimal

namespace SignedCover.Window
open Greedy Adjacency Saturation ExactRuler RulerInterval.Relative Finset Filter Topology
variable {K t H : ℕ}

def passes (K H : ℕ) (b : Bin (H-(K+2))) : Bool :=
  decide (∀ i, K+2+i.val ≤ H → b i ≤ lmCap (K+2+i.val))

def width (K H : ℕ) := max 1 (H / (K+2))

def estimate (K t H : ℕ) : ℕ :=
  let ws := greedyList lmCap (K+1) t
  count (K+2) (width K H) (passes K H) ws.length ws [] 0

lemma width_ok (K H : ℕ) :
    K+2+(H-(K+2)) < (width K H+1)*(K+2) := by
  have ha := Nat.mod_lt H (show 0 < K+2 by omega)
  have hb := Nat.mod_add_div H (K+2)
  have hc := Nat.mul_le_mul_left (K+2) (show H/(K+2) ≤ width K H from le_max_right _ _)
  have hd := Nat.mul_le_mul_left (K+2) (show 1 ≤ width K H from le_max_left _ _)
  rw [Nat.add_mul,one_mul,mul_comm (width K H)]
  omega

theorem estimate_eq (hh : K+1 ≤ H) (t : ℕ) :
    estimate K t H = short H (K*(K+1)/2+t) (greedySum lmCap (K+1) t) := by
  have hs : (greedyList lmCap (K+1) t).Pairwise (· ≤ ·) := by
    rw [← stock_list]
    exact inventoryList_sorted _ _
  unfold estimate
  dsimp only
  rw [histogram (width_ok K H) (by unfold width; omega) _ hs,partial_eq,
    ← List.toFinset_card_of_nodup ((nodup_validWords _ _).filter _)]
  congr 1
  ext g
  simp only [List.mem_toFinset,List.mem_filter,mem_validWords_iff _ hs,Function.comp_apply,
    passes,decide_eq_true_eq,band]
  constructor
  · rintro ⟨⟨hp,ha⟩,hc⟩
    have hg : ∀ x ∈ g, 0 < x := fun x hx => greedyList_pos _ _ _ x (hp.mem_iff.mp hx)
    refine (short_words _ _ _ _).mpr ⟨hg,?_,?_,hp.sum_eq.trans (greedyList_sum _ _ _)⟩
    · rw [hp.length_eq,greedyList_length,cap_lmCap_eq]
    intro d hd
    by_cases h : d ≤ K+1
    · by_cases hz : d = 0
      · rw [hz,count_segSums_zero hg]; omega
      rw [count_segSums_eq_count_add_multiSegSums,
        (adjSumGe_iff_count_multiSegSums_zero hg).mp ((bridge _ _).mp ha) d (by omega) h,
        add_zero,hp.count_eq,greedyList_count,greedyCount,if_neg hz,if_pos h]
    · have e := hc ⟨d-(K+2),by omega⟩ (by simp; omega)
      simpa only [show K+2+(d-(K+2)) = d by omega] using e
  · intro hg
    obtain ⟨ht,hp⟩ := partial_structure hh rfl hg
    exact ⟨⟨hp,(bridge _ _).mpr (mem_tree.mp ht).2.2⟩,
      fun i hi => ((short_words _ _ _ _).mp hg).2.2.1 _ hi⟩

theorem estimate_limit (t : ℕ → ℕ) (ht : ∀ᶠ K in atTop, t K ≤ K) :
    Tendsto (fun K : ℕ => (estimate K (t K) (depth K):ℝ) /
      (2*(Marks.rulers (K*(K+1)/2+t K)).ncard)) atTop (𝓝 1) := by
  apply (shorter_limit t ht).congr'
  filter_upwards [eventually_ge_atTop 30,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 12000000)] with K hk hl
  rw [estimate_eq (depth_bounds hk hl).1]

end SignedCover.Window
#print axioms SignedCover.Window.estimate_eq
#print axioms SignedCover.Window.estimate_limit
