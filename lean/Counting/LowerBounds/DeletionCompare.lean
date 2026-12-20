import Counting.LowerBounds.DeletionEncode

noncomputable section
namespace RulerInterval.Deletion
open Finset Real Filter
open scoped Topology
variable {A B : Finset ℕ} {x d n : ℕ} {f g : ℕ → ℕ}
variable {r M δ : ℝ} {S : Finset ℕ}

lemma valid : A ∈ sets n f ↔ A ⊆ range n ∧ ∀ d, hits A d ≤ f d := by
  classical
  simp only [sets,mem_filter,mem_powerset,counts]

lemma clean {L : ℕ} (h : ∀ d, hits A d ≤ f d) :
    ∃ B ⊆ A, A.card ≤ B.card + ∑ i ∈ range L, f i ∧ ∀ d < L, hits B d = 0 := by
  let E := (range L).biUnion (starts A)
  have he : E.card ≤ ∑ i ∈ range L, f i :=
    card_biUnion_le.trans (sum_le_sum fun i _ => h i)
  refine ⟨A \ E,sdiff_subset,?_,?_⟩
  · have := card_le_card (show A ⊆ (A \ E) ∪ E by intro x hx; simp; tauto)
    have := card_union_le (A \ E) E
    omega
  intro d hd
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_not_mem.mpr
  intro x hx
  have hx' := (mem_sdiff.mp (starts_sub _ _ hx)).2
  exact hx' (mem_biUnion.mpr ⟨d,mem_range.mpr hd,starts_mono sdiff_subset _ hx⟩)

def repair (f g : ℕ → ℕ) (n j : ℕ) : Prop :=
  ∀ A ∈ sets n f, ∃ B ∈ sets n g, B ⊆ A ∧ A.card ≤ B.card+j

theorem repairs {m L : ℕ}
    (hm : 0 < M) (hs : ∀ A ∈ sets n f, (A.card:ℝ) ≤ M) (hr : 0 < r)
    (hg : ∀ d ≥ L, r ≤ g d)
    (hc : ∀ d ≥ L, (f d:ℝ) ≤ (1+δ)*g d)
    (ht : log ((n:ℝ)+1)+r*δ ≤ r/2/M*m) :
    repair f g n ((∑ i ∈ range L, f i)+m) := by
  intro A ha
  obtain ⟨hn,hf⟩ := valid.mp ha
  obtain ⟨B,hb,hb',hb0⟩ := clean (L:=L) hf
  have hu : (B.card:ℝ) ≤ M := (Nat.cast_le.mpr (card_le_card hb)).trans (hs A ha)
  have hfg (d) (hd : d ∈ Ico L n) : (hits B d:ℝ) ≤ (1+δ)*g d :=
    (Nat.cast_le.mpr ((card_le_card (starts_mono hb d)).trans (hf d))).trans
      (hc d (mem_Ico.mp hd).1)
  obtain ⟨C,hC,hC',hCg⟩ := thin hr (fun d hd => hg d (mem_Ico.mp hd).1)
    hm hu hfg (by rw [Nat.card_Ico]; omega) ht
  have hn' := hC.trans (hb.trans hn)
  refine ⟨C,valid.mpr ⟨hn',?_⟩,hC.trans hb,by omega⟩
  intro d
  by_cases hl : d < L
  · exact (card_le_card (starts_mono hC d)).trans ((hb0 d hl).le.trans (Nat.zero_le _))
  by_cases hd : d < n
  · exact hCg d (mem_Ico.mpr ⟨by omega,hd⟩)
  rw [outside hn' (by omega)]
  exact Nat.zero_le _

theorem comparison {m L : ℕ}
    (hm : 0 < M) (hs : ∀ A ∈ sets n f, (A.card:ℝ) ≤ M) (hr : 0 < r)
    (hg : ∀ d ≥ L, r ≤ g d)
    (hc : ∀ d ≥ L, (f d:ℝ) ≤ (1+δ)*g d)
    (ht : log ((n:ℝ)+1)+r*δ ≤ r/2/M*m) :
    (sets n f).card ≤ (sets n g).card*(n+1)^((∑ i ∈ range L, f i)+m) := by
  exact compare (repairs hm hs hr hg hc ht)

end RulerInterval.Deletion
#print axioms RulerInterval.Deletion.comparison
