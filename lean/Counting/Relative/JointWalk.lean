import Counting.Relative.JointLimit
import Counting.Complements.SignedWindow

namespace RulerInterval.Relative.Joint
open Finset Greedy Adjacency ExactRuler Saturation SignedCover
variable {K m t h : ℕ} {D : Finset ℕ}

def tracked (K : ℕ) (D : Finset ℕ) := Icc (K+2) (64*K) ∪ D

def testBins (K : ℕ) (D : Finset ℕ) (b : ↥(tracked K D) → ℕ) :=
  decide (∀ i, if i.val ∈ D then i.val ≤ b i else b i ≤ lmCap i.val)

def walk (K : ℕ) (D : Finset ℕ) :
    ℕ → Gaps → Gaps → (↥(tracked K D) → ℕ) → ℕ
  | 0, _, _, b => if testBins K D b then 1 else 0
  | n+1, ws, v, b => ∑ x ∈ ws.toFinset,
      if K+2 ≤ x + v.headD (K+2) then
        walk K D n (ws.erase x) ((x::v).take (2*K))
          (fun i => (prefixSums (x::v)).count i.val + b i)
      else 0

def entry (K t : ℕ) (D : Finset ℕ) :=
  let ws := greedyList lmCap (K+1) t
  walk K D ws.length ws [] 0

def indices (hm : 64*K ≤ m) (hd : D ⊆ far K m) (i : ↥(tracked K D)) : Fin (m+1) :=
  ⟨i.val-(K+2),by
    have hi := i.property
    rcases mem_union.mp hi with h|h
    · have := mem_Icc.mp h; omega
    · have := mem_Icc.mp (hd h); omega⟩

lemma recover (hk : 0 < K) (hm : 64*K ≤ m) (hd : D ⊆ far K m) (i : ↥(tracked K D)) :
    K+2+(indices hm hd i).val = i.val := by
  simp only [indices]
  rcases mem_union.mp i.property with h|h
  · have := mem_Icc.mp h; omega
  · have := mem_Icc.mp (hd h)
    omega

lemma project (hk : 0 < K) (hm : 64*K ≤ m) (hd : D ⊆ far K m) (n : ℕ)
    (ws v : Gaps) (b : Bin m) :
    walk K D n ws v (b ∘ indices hm hd) =
      Window.count (K+2) K (fun c => testBins K D (c ∘ indices hm hd)) n ws v b := by
  induction n generalizing ws v b with
  | zero => rfl
  | succ n ih =>
    rw [walk,Window.count]
    refine sum_congr rfl fun x _ => ?_
    split
    · rw [← ih]
      congr 1
      funext i
      simp only [Function.comp_apply,Pi.add_apply,Window.hits,recover hk]
    · rfl

theorem entry_eq (hk : 0 < K) (hm : 64*K ≤ m) (hm' : m = K*(K+1)/2+t)
    (hb : m ≤ K^2) (hd : D ⊆ far K m) :
    entry K t D = (intersect (partialWords (64*K) m (greedySum lmCap (K+1) t))
      (bad K m) D).card := by
  have hs : (greedyList lmCap (K+1) t).Pairwise (· ≤ ·) := by
    rw [← stock_list]
    exact inventoryList_sorted _ _
  have hq : K+2+m < (K+1)*(K+2) := by nlinarith
  unfold entry
  dsimp only
  rw [show (0 : ↥(tracked K D) → ℕ) = (0 : Bin m) ∘ indices hm hd from rfl,
    project hk hm hd,Window.histogram hq hk _ hs,
    ← List.toFinset_card_of_nodup ((nodup_validWords _ _).filter _)]
  congr 1
  ext g
  simp only [List.mem_toFinset,List.mem_filter,mem_validWords_iff _ hs,Function.comp_apply,
    testBins,decide_eq_true_eq,band,recover hk,intersect,mem_filter]
  constructor
  · rintro ⟨⟨hp,ha⟩,hc⟩
    have hg : ∀ x ∈ g, 0 < x := fun x hx => greedyList_pos _ _ _ x (hp.mem_iff.mp hx)
    constructor
    · refine (short_words _ _ _ _).mpr ⟨hg,?_,?_,hp.sum_eq.trans (greedyList_sum _ _ _)⟩
      · rw [hp.length_eq,greedyList_length,cap_lmCap_eq,hm']
      intro d h
      by_cases hl : d ≤ K+1
      · by_cases hz : d = 0
        · rw [hz,count_segSums_zero hg]; omega
        rw [count_segSums_eq_count_add_multiSegSums,
          (adjSumGe_iff_count_multiSegSums_zero hg).mp ((bridge _ _).mp ha) d (by omega) hl,
          add_zero,hp.count_eq,greedyList_count,greedyCount,if_neg hz,if_pos hl]
      · have hn : d ∉ D := fun he => by have := mem_Icc.mp (hd he); omega
        simpa [hn] using hc ⟨d,mem_union_left _ (mem_Icc.mpr ⟨by omega,h⟩)⟩
    · intro d he
      refine mem_filter.mpr ⟨hd he,?_⟩
      simpa [he] using hc ⟨d,mem_union_right _ he⟩
  · rintro ⟨hg,he⟩
    obtain ⟨ht,hp⟩ := partial_structure (by omega) hm' hg
    refine ⟨⟨hp,(bridge _ _).mpr (mem_tree.mp ht).2.2⟩,fun i => ?_⟩
    split
    · next hi => exact of_decide_eq_true (mem_filter.mp (he hi)).2
    · next hi =>
      have h := (mem_union.mp i.property).resolve_right hi
      exact ((short_words _ _ _ _).mp hg).2.2.1 _ (mem_Icc.mp h).2

end RulerInterval.Relative.Joint
#print axioms RulerInterval.Relative.Joint.entry_eq
