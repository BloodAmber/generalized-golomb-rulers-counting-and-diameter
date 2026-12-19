import Foundations.Adjacency
import Foundations.Saturation

/- An exact finite counting identity, including the unsaturated last layer.
   The bad count is computed, not axiomatized. -/
namespace ExactRuler
open Greedy Saturation Adjacency

def Valid (f : Nat → Nat) (m : Nat) (g : List Nat) : Prop :=
  (∀ d ∈ g, 0 < d) ∧ g.length = m ∧ ∀ d, (segSums g).count d ≤ f d

def Minimal (f : Nat → Nat) (m : Nat) (g : List Nat) : Prop :=
  Valid f m g ∧ ∀ g', Valid f m g' → g.sum ≤ g'.sum

theorem bridge (T : Nat) : ∀ g, AdjOk T g ↔ AdjSumGe T g
  | [] => by simp [AdjOk, AdjSumGe]
  | [_] => by simp [AdjOk, AdjSumGe]
  | x :: y :: xs => by
    rw [AdjOk, AdjSumGe, bridge T (y :: xs)]

def stock (f : Nat → Nat) (K t i : Nat) := if i = K+1 then t else f i

theorem stock_list (f : Nat → Nat) (K t : Nat) :
    inventoryList (stock f K t) (K+1) = greedyList f K t := by
  have h (n : Nat) (hn : n ≤ K) : inventoryList (stock f K t) n = greedyPrefix f n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [inventoryList, greedyPrefix, ih (by omega)]
      simp [stock, show n + 1 ≠ K + 1 by omega]
  rw [inventoryList, h K (by omega)]
  simp [stock, greedyList]

def proposals (f : Nat → Nat) (K t : Nat) :=
  validWords (K+1) (inventoryList (stock f K t) (K+1))

def accepts (f : Nat → Nat) (K t : Nat) (g : List Nat) : Bool :=
  decide (t + (multiSegSums g).count (K+1) ≤ f (K+1)) &&
    (multiSegSums g).all (fun d => decide (K+2 ≤ d → (multiSegSums g).count d ≤ f d))

def good (f : Nat → Nat) (K t : Nat) := (proposals f K t).filter (accepts f K t)
def bad (f : Nat → Nat) (K t : Nat) := (proposals f K t).filter (!accepts f K t ·)

theorem accepts_iff (f : Nat → Nat) (K t : Nat) (g : List Nat) :
    accepts f K t g = true ↔
    t + (multiSegSums g).count (K+1) ≤ f (K+1) ∧
    ∀ d, K+2 ≤ d → (multiSegSums g).count d ≤ f d := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨h,fun d hd => ?_⟩
    by_cases e : d ∈ multiSegSums g
    · exact h' d e hd
    · simp [List.count_eq_zero_of_not_mem e]
  · exact fun ⟨h,h'⟩ => ⟨h, fun d _ => h' d⟩

theorem mem_good (f : Nat → Nat) (K t : Nat) (g : List Nat) :
    g ∈ good f K t ↔ Valid f (cap f K+t) g ∧ g.sum = greedySum f K t := by
  rw [good, List.mem_filter, proposals, mem_validWords_iff _ (inventoryList_sorted _ _),
    stock_list, bridge, accepts_iff]
  simp only [Valid, and_assoc]
  exact (greedy_minimizer_iff_reduction f K t g).symm

theorem no_duplicates (f : Nat → Nat) (K t : Nat) : (good f K t).Nodup :=
  (nodup_validWords _ _).filter _

theorem exact_product (f : Nat → Nat) (K t : Nat) :
    ((good f K t).length + (bad f K t).length) * invFact (stock f K t) (K+1) =
    adjProduct (K+1) (greedyList f K t) := by
  have sizes (l : List (List Nat)) : (l.filter (accepts f K t)).length +
      (l.filter (!accepts f K t ·)).length = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih => cases h : accepts f K t a <;> simp [h] <;> omega
  rw [good, bad, sizes, proposals, inventory_count_mul_eq_adjProduct,
    stock_list]

theorem mem_minimal (f : Nat → Nat) (K t : Nat) (hne : (good f K t).length > 0)
    (g : List Nat) : g ∈ good f K t ↔ Minimal f (cap f K+t) g := by
  have lb (w : List Nat) (hw : Valid f (cap f K+t) w) : greedySum f K t ≤ w.sum :=
    greedy_lower_bound_of_segSums f K t w hw.1 hw.2.2 hw.2.1
  rw [mem_good]
  constructor
  · rintro ⟨hv,he⟩
    exact ⟨hv, fun w hw => by rw [he]; exact lb w hw⟩
  · rintro ⟨hv,hm⟩
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hne)
    obtain ⟨hw',he⟩ := (mem_good f K t w).mp hw
    exact ⟨hv,Nat.le_antisymm (by rw [← he]; exact hm w hw') (lb g hv)⟩

#print axioms exact_product
#print axioms mem_minimal
#print axioms mem_good
#print axioms no_duplicates
end ExactRuler
