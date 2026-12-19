import Counting.Relative.MirrorSplit

noncomputable section
namespace RulerInterval.Relative
open Greedy Finset LMTransfer Marks
variable {m S : ℕ} {g : List ℕ}

def pal (m S : ℕ) := (LMTransfer.layer m S).filter fun g => g.reverse = g
def mirrors (S : ℕ) := (range (S+1)).biUnion fun m => pal m S

lemma pal_card (S : ℕ) : (mirrors S).card = symmetric S := by
  rw [mirrors,card_biUnion]
  · simp [pal,symmetric,fixed,sum_boole]
  intro m _ r _ h
  apply disjoint_left.mpr
  intro g hg hr
  exact h (((mem_layer.mp (mem_filter.mp hg).1).1.2.1).symm.trans
    (mem_layer.mp (mem_filter.mp hr).1).1.2.1)

lemma as_set {n : ℕ} (hp : ∀ x ∈ g, 0 < x) (hs : g.sum < n)
    (hf : ∀ d, (segSums g).count d ≤ halfCap d) :
    marks g ∈ sets n halfCap := by
  classical
  rw [sets,mem_filter,mem_powerset,sorted_marks hp,distances]
  refine ⟨fun x hx => ?_,hf⟩
  have := build_le 0 g x (List.mem_toFinset.mp hx)
  exact mem_range.mpr (by omega)

lemma left_valid (hg : g ∈ pal m S) :
    let l := g.take (m/2)
    (∀ x ∈ l, 0 < x) ∧ l.sum ≤ S/2 ∧ ∀ d, (segSums l).count d ≤ halfCap d := by
  obtain ⟨hw,hr⟩ := mem_filter.mp hg
  obtain ⟨⟨hp,hl,hv⟩,hs⟩ := mem_layer.mp hw
  obtain ⟨a,_,ha⟩ := pal_split hl hr
  intro l
  change g = l ++ a ++ l.reverse at ha
  rw [ha,List.sum_append,List.sum_append,List.sum_reverse] at hs
  refine ⟨fun x hx => hp x (List.mem_of_mem_take hx),by omega,fun d => ?_⟩
  specialize hv d
  rw [ha] at hv
  have ht := (join_lower (l++a) l.reverse d).trans hv
  rw [reversed_counts] at ht
  have := join_lower l a d
  unfold lmCap at ht
  unfold halfCap
  omega

theorem mirror_upper (S : ℕ) :
    symmetric S ≤ (S+1)*(sets (S/2+1) halfCap).card := by
  unfold symmetric
  apply le_trans (b:=∑ _ ∈ range (S+1), (sets (S/2+1) halfCap).card)
  · apply sum_le_sum
    intro m _
    have he : fixed m S = (pal m S).card := by simp [fixed,pal,sum_boole]
    rw [he]
    apply card_le_card_of_injOn (fun g => marks (g.take (m/2)))
    · intro g hg
      obtain ⟨hp,hs,hf⟩ := left_valid hg
      exact as_set hp (Nat.lt_succ_of_le hs) hf
    intro g hg l hl e
    have he' := marks_injective (left_valid hg).1 (left_valid hl).1 e
    obtain ⟨hw,hr⟩ := mem_filter.mp hg
    obtain ⟨hw',hr'⟩ := mem_filter.mp hl
    obtain ⟨⟨_,hg1,_⟩,hg2⟩ := mem_layer.mp hw
    obtain ⟨⟨_,hl1,_⟩,hl2⟩ := mem_layer.mp hw'
    obtain ⟨a,ha,hga⟩ := pal_split hg1 hr
    obtain ⟨b,_,hlb⟩ := pal_split hl1 hr'
    rw [he'] at hga
    rw [hga,List.length_append,List.length_append] at hg1
    rw [hlb,List.length_append,List.length_append] at hl1
    rw [hga,List.sum_append,List.sum_append] at hg2
    rw [hlb,List.sum_append,List.sum_append] at hl2
    have hab := same_middle (r:=b) ha (by omega) (by omega)
    rw [hab] at hga
    exact hga.trans hlb.symm
  · simp

end RulerInterval.Relative
#print axioms RulerInterval.Relative.mirror_upper
