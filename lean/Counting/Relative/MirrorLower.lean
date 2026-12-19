import Counting.Relative.MirrorUpper

noncomputable section
namespace RulerInterval.Relative
open Greedy Finset LMTransfer Marks
variable {K S : ℕ} {g : List ℕ}

def joinMirror (S : ℕ) (g : List ℕ) := g ++ (S-2*g.sum)::g.reverse

lemma reflected (hp : ∀ x ∈ g, 0 < x) (hf : ∀ d, (segSums g).count d ≤ halfCap d)
    (hs : 2*g.sum + 2*g.length + 2 ≤ S) :
    joinMirror S g ∈ mirrors S := by
  let x := S-2*g.sum
  have hx : 2*g.length+1 < x := by unfold x; omega
  have hl : (joinMirror S g).length = 2*g.length+1 := by simp [joinMirror]; omega
  have hw : (joinMirror S g).sum = S := by simp [joinMirror]; omega
  have hp' : ∀ y ∈ joinMirror S g, 0 < y := by
    change ∀ y ∈ g ++ x::g.reverse, 0 < y
    simp only [List.mem_append,List.mem_cons,List.mem_reverse]
    rintro y (h|rfl|h)
    · exact hp y h
    · omega
    · exact hp y h
  refine mem_biUnion.mpr ⟨2*g.length+1,mem_range.mpr (by omega),
    mem_filter.mpr ⟨mem_layer.mpr ⟨⟨hp',hl,fun d => ?_⟩,hw⟩,?_⟩⟩
  · by_cases hd : d < x
    · change (segSums (g++x::g.reverse)).count d ≤ _
      rw [wide_join g g.reverse hd,reversed_counts]
      specialize hf d
      unfold halfCap at hf
      unfold lmCap
      omega
    · have hb := short_bound hp' d
      unfold lmCap
      omega
  · simp [joinMirror,List.append_assoc]

lemma join_injective (S : ℕ) : Function.Injective (joinMirror S) := by
  intro g l h
  have hn := congrArg List.length h
  simp only [joinMirror,List.length_append,List.length_cons,List.length_reverse] at hn
  have he : g.length = l.length := by omega
  have ht := congrArg (List.take g.length) h
  change (joinMirror S g).take g.length = (joinMirror S l).take g.length at ht
  unfold joinMirror at ht
  rw [List.take_left,he,List.take_left] at ht
  exact ht

def innerSize (K : ℕ) := K^3/6+1

lemma inner_bounds (hk : 30 ≤ K) :
    (1/2:ℝ)*K^3/3 ≤ innerSize K ∧
    (innerSize K:ℝ) ≤ (1/2:ℝ)*((K:ℝ)+1)^3/3 := by
  have hb : 6*(innerSize K:ℝ) ≤ (K:ℝ)^3+6 := by
    exact_mod_cast (show 6*innerSize K ≤ K^3+6 by unfold innerSize; omega)
  have ha : (K:ℝ)^3 ≤ 6*(innerSize K:ℝ) := by
    exact_mod_cast (show K^3 ≤ 6*innerSize K by unfold innerSize; omega)
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  constructor <;> nlinarith

lemma room (hk : 30 ≤ K) (h : band K S) (hp : ∀ x ∈ g, 0 < x)
    (hs : g.sum ≤ innerSize K) (hf : ∀ d, (segSums g).count d ≤ halfCap d) :
    2*g.sum + 2*g.length + 2 ≤ S := by
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  have hn : ((innerSize K+1:ℕ):ℝ) ≤ (1/2:ℝ)*((K:ℝ)+1)^3/3 := by
    have hh : 6*(innerSize K:ℝ) ≤ (K:ℝ)^3+6 := by
      exact_mod_cast (show 6*innerSize K ≤ K^3+6 by unfold innerSize; omega)
    push_cast
    nlinarith
  have hc := gap_ceiling (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)≤0)
    (by linarith : 1 ≤ (K:ℝ)) hn
    (f:=halfCap) (fun i _ => by
      have he : 2*(halfCap i:ℝ) ≤ i := by exact_mod_cast (show 2*halfCap i ≤ i by unfold halfCap; omega)
      linarith) (as_set hp (Nat.lt_succ_of_le hs) hf)
  have he : gaps (marks g) = g.length := by
    have ht := congrArg List.length (sorted_marks hp)
    rw [sorted,length_sort,length_points] at ht
    unfold gaps
    omega
  rw [he] at hc
  have hb : 6*(g.sum:ℝ) ≤ (K:ℝ)^3+6 := by
    exact_mod_cast (show 6*g.sum ≤ K^3+6 by unfold innerSize at hs; omega)
  apply (Nat.cast_le (α:=ℝ)).mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith [h.1]

theorem mirror_lower (hk : 30 ≤ K) (h : band K S) :
    (sets (innerSize K) halfCap).card ≤ 1 + innerSize K * symmetric S := by
  obtain ⟨W,hw,hv⟩ := encode_sets (innerSize K) halfCap
  apply hw.trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  rw [← pal_card]
  apply card_le_card_of_injOn (joinMirror S) _ (join_injective S).injOn
  intro g hg
  obtain ⟨hp,hs,_,hf⟩ := hv g hg
  exact reflected hp hf (room hk h hp hs hf)

end RulerInterval.Relative
#print axioms RulerInterval.Relative.mirror_lower
