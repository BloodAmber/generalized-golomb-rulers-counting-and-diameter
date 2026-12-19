import Counting.Relative.LengthTree

noncomputable section
namespace RulerInterval.LengthTilt
open Greedy Finset Real
variable {K : ℕ} {δ : ℝ}

open Marks
open scoped Classical

private theorem encode_small (n : ℕ) (f : ℕ → ℕ) (b : ℝ) :
    ∃ S : Finset (List ℕ),
      (smallSets n f b).card ≤ 1 + n * S.card ∧
      ∀ g ∈ S, (∀ x ∈ g, 1 ≤ x) ∧ g.sum ≤ n ∧ g.length ≤ n ∧ (g.length:ℝ) ≤ b ∧ ∀ d, (segSums g).count d ≤ f d := by
  classical
  let N := (smallSets n f b).filter Finset.Nonempty
  let S : Finset (List ℕ) := N.image (fun A => (code A).2)
  refine ⟨S, ?_, ?_⟩
  · have hsub :
        smallSets n f b ⊆
          ({∅} : Finset (Finset ℕ)) ∪
            (Finset.range n ×ˢ S).image (fun p => (points p.1 p.2).toFinset) := by
      intro A hA
      rcases A.eq_empty_or_nonempty with rfl | hne
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self ∅)
      · apply Finset.mem_union_right
        have hspec := code_spec hne
        have hmem_range : A ⊆ Finset.range n := by
          have hA' : A ⊆ Finset.range n ∧ ∀ d, (differences (sorted A)).count d ≤ f d := by
            simpa [sets] using (mem_filter.mp hA).1
          exact hA'.1
        have ha_mem_sorted : (code A).1 ∈ sorted A := by
          rw [← hspec.2]
          simp [points]
        have ha_mem_A : (code A).1 ∈ A := (Finset.mem_sort (r := (· ≤ ·))).mp ha_mem_sorted
        have ha_range : (code A).1 ∈ Finset.range n := hmem_range ha_mem_A
        have hg_S : (code A).2 ∈ S :=
          Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hne⟩, rfl⟩
        refine Finset.mem_image.mpr ⟨((code A).1, (code A).2), Finset.mem_product.mpr ⟨ha_range, hg_S⟩, ?_⟩
        rw [hspec.2, sorted, Finset.sort_toFinset]
    calc
      (smallSets n f b).card
        ≤ (({∅} : Finset (Finset ℕ)) ∪
            (Finset.range n ×ˢ S).image (fun p => (points p.1 p.2).toFinset)).card :=
          Finset.card_le_card hsub
      _ ≤ ({∅} : Finset (Finset ℕ)).card +
            ((Finset.range n ×ˢ S).image (fun p => (points p.1 p.2).toFinset)).card :=
          Finset.card_union_le _ _
      _ ≤ 1 + (Finset.range n ×ˢ S).card := by
          rw [Finset.card_singleton]
          exact Nat.add_le_add_left Finset.card_image_le 1
      _ = 1 + n * S.card := by
          simp [Finset.card_product, Finset.card_range]
  · intro g hg
    rcases Finset.mem_image.mp hg with ⟨A, hAN, rfl⟩
    obtain ⟨hA, hne⟩ := Finset.mem_filter.mp hAN
    have hspec := code_spec hne
    have hA' : A ⊆ Finset.range n ∧ ∀ d, (differences (sorted A)).count d ≤ f d := by
      simpa [sets] using (mem_filter.mp hA).1
    have hlast_mem : (code A).1 + (code A).2.sum ∈ sorted A := by
      rw [← hspec.2]
      exact List.mem_of_getLast? (last_point (code A).1 (code A).2)
    have hlast_lt : (code A).1 + (code A).2.sum < n :=
      Finset.mem_range.mp (hA'.1 ((Finset.mem_sort (r := (· ≤ ·))).mp hlast_mem))
    have h1 : (code A).2.length + 1 = A.card := by
      rw [← length_points (code A).1 (code A).2, hspec.2, sorted, Finset.length_sort]
    have eq : (code A).2.length = gaps A := by unfold gaps; omega
    have hlen_le : (code A).2.length + 1 ≤ n := by
      have h2 : A.card ≤ n := by
        simpa [Finset.card_range] using Finset.card_le_card hA'.1
      omega
    refine ⟨hspec.1, by omega, by omega, eq.symm ▸ (mem_filter.mp hA).2, fun d => ?_⟩
    rw [← distances (code A).1 (code A).2, hspec.2]
    exact hA'.2 d


def totalBill (K n : ℕ) (δ : ℝ) (f : ℕ → ℕ) (b : ℝ) :=
  cost (3*rate K δ/4) (reduced K δ) K n f + rate K δ/4*K*b

theorem count (h : Ready K δ) (n : ℕ) (f : ℕ → ℕ) {b : ℝ} (hb : 0 ≤ b) :
    ((smallSets n f b).card:ℝ) ≤
      (1+(n:ℝ)*(n+1)*K) * exp (totalBill K n δ f b) := by
  obtain ⟨S,hcard,hg⟩ := encode_small n f b
  let R := range (n+1)
  let L := fun m => S.filter (fun g => g.length = m)
  have he : S.card = ∑ m ∈ R, (L m).card := by
    exact card_eq_sum_card_fiberwise (f:=List.length)
      (fun g h => mem_range.mpr (Nat.lt_succ_of_le (hg g h).2.2.1))
  have hp := h.bp
  have hc : 0 ≤ totalBill K n δ f b := by
    unfold totalBill cost
    have ht := sum_nonneg (s:=Icc 1 K) (fun i _ => mul_nonneg (Nat.cast_nonneg (α:=ℝ) (f i)) (nn h i))
    positivity
  have bound (m : ℕ) : ((L m).card:ℝ) ≤ (K:ℝ)*exp (totalBill K n δ f b) := by
    rcases (L m).eq_empty_or_nonempty with hl|⟨g,hg'⟩
    · rw [hl,card_empty,Nat.cast_zero]; positivity
    have hm (g) (hl : g ∈ (L m).toList) := mem_filter.mp (Finset.mem_toList.mp hl :
      g ∈ S.filter (fun g => g.length = m))
    have hm' : (m:ℝ) ≤ b := by
      obtain ⟨hs,heq⟩ := mem_filter.mp hg'
      rw [← heq]
      exact (hg g hs).2.2.2.1
    rw [← Finset.length_toList]
    apply (fixed h f _ (Finset.nodup_toList _) m
      (fun g hl => (hm g hl).2) (fun g hl => (hg g (hm g hl).1).1)
      (fun g hl => (hg g (hm g hl).1).2.1) (fun g hl => (hg g (hm g hl).1).2.2.2.2)).trans
    apply mul_le_mul (h.hcap K) _ (exp_pos _).le h.kpos.le
    rw [exp_le_exp,bill,totalBill]
    gcongr
  have hi : ((smallSets n f b).card:ℝ) ≤ 1 + (n:ℝ)*S.card := by exact_mod_cast hcard
  apply hi.trans
  rw [he,Nat.cast_sum,add_mul,one_mul,mul_assoc _ (K:ℝ),mul_assoc (n:ℝ)]
  apply add_le_add (one_le_exp hc)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa [R] using (sum_le_sum (s:=R) (fun m _ => bound m))

end RulerInterval.LengthTilt
#print axioms RulerInterval.LengthTilt.count
