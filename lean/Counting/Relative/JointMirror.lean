import Counting.Relative.JointExact
import Counting.Relative.MirrorCache
import Counting.Relative.SpanOrbits

namespace RulerInterval.Relative.Joint
open Greedy Finset LMTransfer
variable {K m t S : ℕ} {D : Finset ℕ}

def mirror (K m : ℕ) (D : Finset ℕ) : ℕ → ℕ → List ℕ → ℕ
  | 0,L,g =>
      let w := around g (center L)
      if LMTransfer.fits (64*K) (state (64*K) w) ∧ w.length = m ∧ failAll D w then 1 else 0
  | r+1,L,g => if LMTransfer.fits (64*K) (state (64*K) g) then
      ∑ x ∈ Icc 1 (L/2), mirror K m D r (L-2*x) (x::g) else 0

lemma mirror_count (K m : ℕ) (D : Finset ℕ) (r L : ℕ) (g : List ℕ) :
    mirror K m D r L g = ((frames (64*K) r L g).filter fun p =>
      (around g p).length = m ∧ failAll D (around g p)).card := by
  induction r generalizing L g with
  | zero =>
    rw [mirror,frames]
    split_ifs <;> simp_all [filter_singleton]
    split <;> simp_all
  | succ r ih =>
    rw [mirror]
    split
    · rw [frames,filter_biUnion,card_biUnion]
      · refine sum_congr rfl fun x _ => ?_
        have hi : Function.Injective (frame x) := by
          intro a b h; simpa [frame] using h
        rw [ih,filter_image,card_image_of_injective _ hi]
        simp only [around_frame]
      · intro i _ j _ hij
        apply disjoint_left.mpr
        intro p hp hq
        obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_filter.mp hp).1
        obtain ⟨b,_,he⟩ := mem_image.mp (mem_filter.mp hq).1
        exact hij (List.cons.inj he).1.symm
    · next hn =>
      symm
      rw [card_eq_zero]
      refine eq_empty_of_forall_not_mem fun p hp => ?_
      have h := (mem_frames _ _ _ _ _).mp (mem_filter.mp hp).1
      exact hn ((fits_to _ _).mpr (suffix_to h.2.2.2.2))

def symmetricCount (K m S : ℕ) := combine K m (fun D => mirror K m D (m/2) S [])

theorem symmetric_eq (hk : 0 < K) (hm : m ≤ K^2) :
    symmetricCount K m S = (LMTransfer.fixed m S:ℤ) := by
  let A := (partialWords (64*K) m S).filter fun g => g.reverse = g
  have he : (A.filter fun g => bad K m g = ∅).card = LMTransfer.fixed m S := by
    unfold A LMTransfer.fixed
    rw [filter_comm,clear hk,← sum_filter]
    simp
  rw [← he]
  apply subfamily hk hm (filter_subset _ _)
  intro D hd
  rw [mirror_count]
  congr 1
  ext g
  simp only [mem_filter,mem_frames,around,List.reverse_nil,List.nil_append,List.append_nil,
    intersect,A,partialWords,short_words,legalTo,test]
  have hb : failAll D g ↔ D ⊆ bad K m g :=
    ⟨fun h d hd' => mem_filter.mpr ⟨hd hd',decide_eq_true (h d hd')⟩,
     fun h d hd' => of_decide_eq_true (mem_filter.mp (h hd')).2⟩
  rw [hb]
  constructor
  · tauto
  · rintro ⟨⟨⟨hp,hl,hv,hs⟩,hr⟩,hg⟩
    exact ⟨⟨by rw [hl],hs,hp,hr,hv⟩,hl,hg⟩

def allAt (K t : ℕ) : ℤ :=
  let S := greedySum lmCap (K+1) t
  ∑ m ∈ range (K*(K+1)/2+t+1), (exactSpan K m S + symmetricCount K m S)

theorem all_eq (hk : 128 ≤ K) (ht : t ≤ K) :
    allAt K t = 2*((atSpan (greedySum lmCap (K+1) t)).ncard:ℤ) := by
  rw [(all_sizes_eq K t).2,← Nat.cast_ofNat (n:=2),← Nat.cast_mul,exact_all,Nat.cast_sum]
  refine sum_congr rfl fun m hm => ?_
  have hb := (Nat.le_of_lt_succ (mem_range.mp hm)).trans (sizes hk ht rfl).2
  rw [exact_span (by omega) hb,symmetric_eq (by omega) hb,Nat.cast_add]

end RulerInterval.Relative.Joint
#print axioms RulerInterval.Relative.Joint.all_eq
