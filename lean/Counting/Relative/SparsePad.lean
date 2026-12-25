import Counting.Relative.AllSizes

namespace RulerInterval.Relative.Fine
open Finset Greedy LMTransfer

lemma short_pad {H m D S : ℕ} (h : D + H < S) :
    short H m D ≤ short H (m + 1) S := by
  let x := S - D
  have hx : H < x := by unfold x; omega
  rw [short, short, count_eq, count_eq]
  apply card_le_card_of_injOn (fun g => x :: g)
  · intro g hg
    obtain ⟨hp, hl, hv, he⟩ := (short_words H g m D).mp hg
    refine (short_words H (x :: g) (m + 1) S).mpr
      ⟨List.forall_mem_cons.mpr ⟨by omega, hp⟩, by simp [hl], ?_,
        by rw [List.sum_cons, he]; unfold x; omega⟩
    intro d hd
    have hn : d ∉ prefixSums (x :: g) := by
      rw [prefixSums, List.mem_cons, List.mem_map]
      rintro (e | ⟨z, _, e⟩) <;> omega
    rw [segSums, List.count_append, List.count_eq_zero_of_not_mem hn, zero_add]
    exact hv d hd
  · intro g _ l _ e
    exact (List.cons.inj e).2

lemma sumShort_pos {H S : ℕ} (hs : 2 ≤ S) (hh : H < S) :
    1 ≤ sumShort H S S := by
  have h0 : 1 ≤ short H 0 0 := by
    rw [short, count_eq]
    have hmem : ([] : List ℕ) ∈ words H 0 0 (state H []) :=
      (short_words H [] 0 0).mpr ⟨by simp, rfl, by simp [test, segSums], rfl⟩
    exact Finset.one_le_card.mpr ⟨[], hmem⟩
  exact (h0.trans (short_pad (by omega : 0 + H < S))).trans
    (single_le_sum (f := fun r => short H r S) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (by omega : 0 + 1 < S + 1)))

theorem sparse_pad {p H S : ℕ} (hp : p + H ≤ S) (hs : 2 ≤ S) (hh : H < S) :
    total H p ≤ (p + 1) ^ 3 * sumShort H S S := by
  have ht := sumShort_pos hs hh
  rw [total]
  apply le_trans (b := sumShort H S S +
      ∑ _a ∈ range p, ∑ _m ∈ range p, ∑ _D ∈ range p, sumShort H S S)
  · refine Nat.add_le_add ht (sum_le_sum fun a _ => sum_le_sum fun m hm =>
      sum_le_sum fun D hD => ?_)
    have hm' := mem_range.mp hm
    have hD' := mem_range.mp hD
    split
    · exact (short_pad (by omega : D + H < S)).trans
        (single_le_sum (f := fun r => short H r S) (fun _ _ => Nat.zero_le _)
          (mem_range.mpr (by omega : m + 1 < S + 1)))
    exact Nat.zero_le _
  simp only [sum_const, card_range, smul_eq_mul]
  nlinarith [show 0 ≤ p ^ 2 * sumShort H S S from Nat.zero_le _,
    show 0 ≤ p * sumShort H S S from Nat.zero_le _]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.sparse_pad
