import Counting.Relative.IntervalRelative
import Counting.Exact.ShortInterval

noncomputable section
namespace RulerInterval.Relative
open Finset Real RulerGrid Greedy Classical Marks

def bySpan (m S D : ℕ) :=
  ((sets (S+1) (capTo (S+1) D)).filter Finset.Nonempty).filter
    fun A => LMTransfer.index A = (0,m,S)

lemma span_sandwich {m S D : ℕ} {M : ℝ} (hm : (m:ℝ)+1 ≤ M) :
    LMTransfer.N m S ≤ (bySpan m S D).card ∧
    (bySpan m S D).card ≤ LMTransfer.N m S + (rejected (S+1) D M).card := by
  let B := (LMTransfer.nonemptySets (S+1)).filter
    fun A => LMTransfer.index A = (0,m,S)
  have hb : B.card = LMTransfer.N m S := by
    unfold B
    rw [LMTransfer.fiber,if_pos (by omega)]
  rw [← hb]
  constructor
  · apply card_le_card
    intro A ha
    obtain ⟨ha,hx⟩ := mem_filter.mp ha
    obtain ⟨ha,hne⟩ := mem_filter.mp ha
    rw [sets,mem_filter,mem_powerset] at ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨cut_spec.mpr ⟨ha.1,fun d _ => ha.2 d⟩,hne⟩,hx⟩
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro A ha
  obtain ⟨ha,hx⟩ := mem_filter.mp ha
  obtain ⟨ha,hne⟩ := mem_filter.mp ha
  obtain ⟨hs,hf⟩ := cut_spec.mp ha
  by_cases h : ∀ d, pairs A d ≤ lmCap d
  · apply mem_union_left
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,hne⟩,hx⟩
    rw [sets,mem_filter,mem_powerset]
    exact ⟨hs,h⟩
  push_neg at h
  obtain ⟨d,h⟩ := h
  have hl : D < d := lt_of_not_ge fun he => not_lt_of_ge (hf d he) h
  unfold lmCap at h
  have hac : A.card ≤ S+1 := by simpa using card_le_card hs
  have hu : d ≤ S+1 := by have := pairs_card A d; omega
  have he : A.card = m+1 := by
    rw [LMTransfer.index,Prod.mk.injEq,Prod.mk.injEq] at hx
    rw [← hx.2.1,← length_points (code A).1,(code_spec hne).2,sorted,length_sort]
  exact mem_union_right _ (mem_biUnion.mpr ⟨d,mem_Ioc.mpr ⟨hl,hu⟩,
    mem_filter.mpr ⟨mem_powerset.mpr hs,by simpa [he] using hm,by omega⟩⟩)

end RulerInterval.Relative
#print axioms RulerInterval.Relative.span_sandwich
