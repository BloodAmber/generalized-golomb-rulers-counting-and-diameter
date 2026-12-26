import Counting.Complements.MatchJoint

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs


lemma tax_rectangle (B : Board) (C : Fin B.n → Fin B.n → ℕ)
    (r c d e : Fin B.n → ℕ)
    (hr : ∀ x y, C x y ≤ r x) (hc : ∀ x y, C x y ≤ c y)
    (hd : ∀ x y, B.A x y * C x y ≤ d x * e y) :
    tax B C ≤ ((∑ x, (d x:ℝ)) * ∑ y, (e y:ℝ)) / B.n +
      B.mean * ((∑ x, (r x:ℝ)) / B.n + (∑ y, (c y:ℝ)) / B.n) := by
  unfold tax
  apply add_le_add
  · calc
      _ ≤ ∑ x, 𝔼 y, (d x:ℝ) * e y := by
        exact sum_le_sum fun x _ => expect_le_expect fun y _ => by exact_mod_cast hd x y
      _ = _ := by simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fin,
        ← sum_div,← mul_sum,← sum_mul]
  · have hm : 0 ≤ B.mean := by
      unfold Board.mean
      exact sum_nonneg fun x _ => expect_nonneg fun y _ => by positivity
    apply mul_le_mul_of_nonneg_left _ hm
    simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
    apply add_le_add
    · apply div_le_div_of_nonneg_right _ (by positivity)
      exact sum_le_sum fun x _ => Nat.cast_le.mpr (Finset.sup_le fun y _ => hr x y)
    · apply div_le_div_of_nonneg_right _ (by positivity)
      exact sum_le_sum fun y _ => Nat.cast_le.mpr (Finset.sup_le fun x _ => hc x y)

def closeRow (q a b : ℕ) : ℕ :=
  if (a=q ∧ b≤q+1) ∨ (b=q ∧ a≤q+1) then 1 else 0

def lowEnd (i : ℕ) (L : Word) : ℕ :=
  if L.head? = some i ∨ L.getLast? = some i then 1 else 0

lemma seam_product {a b : ℕ} (hi : 2*i ≤ T) (hr : room T i a b)
    (hl : ∀ x ∈ ws, late T i x) :
    mark T i (a,b) ws * rim (hit (T+2)) a b ws ≤
      closeRow (T+1-i) a b * lowEnd i ws := by
  rw [← rim_mark hi hr]
  unfold room at hr
  cases ws with
  | nil => simp [rim,contact,show a ≠ i by omega,show b ≠ i by omega]
  | cons x l =>
    have hx := (hl x (by simp)).1
    have hy := (hl _ (List.getLast_mem (show x::l ≠ [] by simp))).1
    simp only [rim,contact,hit,lowEnd,closeRow,List.head?_cons,
      List.getLast?_eq_getLast (show x::l ≠ [] by simp),Option.some.injEq,
      show a ≠ i by omega,show b ≠ i by omega,false_and,if_false,zero_add,add_zero]
    split_ifs <;> first | decide | omega

def rowCap (q a b : ℕ) : ℕ :=
  (if a ≤ q+1 then 1 else 0) + (if b ≤ q+1 then 1 else 0)

def colCap (T i : ℕ) : Word → ℕ
  | [] => if 2*i=T then 1 else 0
  | x::l => (if x ≤ i+1 then 1 else 0) +
    (if (x::l).getLast (by simp) ≤ i+1 then 1 else 0)

lemma seam_caps {a b : ℕ} (hi : 2*i ≤ T) (hr : room T i a b)
    (hl : ∀ x ∈ ws, late T i x) :
    rim (hit (T+2)) a b ws ≤ rowCap (T+1-i) a b ∧
    rim (hit (T+2)) a b ws ≤ colCap T i ws := by
  unfold room at hr
  cases ws with
  | nil =>
    simp only [rim,hit,rowCap,colCap]
    split_ifs <;> omega
  | cons x l =>
    have hx := (hl x (by simp)).1
    have hy := (hl _ (List.getLast_mem (show x::l ≠ [] by simp))).1
    simp only [rim,hit,rowCap,colCap]
    constructor <;> split_ifs <;> omega

lemma port_facts {a : ℕ} {A : Word} (h : Layout T i a A L ws) :
    (∀ p ∈ ports T i a A, room T i p.1 p.2) ∧ (∀ l ∈ L, ∀ x ∈ l, late T i x) := by
  induction h with
  | nil => simp [ports]
  | gap _ hr hl _ ih =>
    simp only [ports,if_pos hr,List.forall_mem_cons]
    exact ⟨⟨hr,ih.1⟩,hl.1,ih.2⟩
  | shut _ hr _ _ ih => simpa only [ports,if_neg hr] using ih

def portAt (i : ℕ) (w : Population K t) (x : Fin (matrix i w).n) :=
  (ports (K+2) i (K+4) (anchors i w)).get (Fin.cast (ports_length (spec i w)).symm x)

def rowTotal (i : ℕ) (w : Population K t) (f : ℕ → ℕ → ℕ) : ℝ :=
  ∑ x, (f (portAt i w x).1 (portAt i w x).2 : ℝ)

def colTotal (i : ℕ) (w : Population K t) (f : Word → ℕ) : ℝ :=
  ∑ y : Fin (matrix i w).n, (f ((parts i w).get y) : ℝ)

theorem third_rectangle (hi : 2*i ≤ K+2) (w : Population K t) :
    tax (matrix i w) (rimMatrix (hit (K+4)) i w) ≤
      rowTotal i w (closeRow (K+3-i)) * colTotal i w (lowEnd i) / (matrix i w).n +
      (matrix i w).mean * (rowTotal i w (rowCap (K+3-i)) / (matrix i w).n +
        colTotal i w (colCap (K+2) i) / (matrix i w).n) := by
  have facts := port_facts (spec i w)
  have hr (x) : room (K+2) i (portAt i w x).1 (portAt i w x).2 :=
    facts.1 _ (List.get_mem _ _)
  have hl (y : Fin (matrix i w).n) := facts.2 ((parts i w).get y) (List.get_mem _ _)
  apply tax_rectangle _ _
    (fun x => rowCap (K+3-i) (portAt i w x).1 (portAt i w x).2)
    (fun y => colCap (K+2) i ((parts i w).get y))
    (fun x => closeRow (K+3-i) (portAt i w x).1 (portAt i w x).2)
    (fun y => lowEnd i ((parts i w).get y))
  · exact fun x y => (seam_caps hi (hr x) (hl y)).1
  · exact fun x y => (seam_caps hi (hr x) (hl y)).2
  · exact fun x y => seam_product hi (hr x) (hl y)

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.tax_rectangle
#print axioms SlotMatch.Cut.seam_product
#print axioms SlotMatch.Cut.seam_caps
#print axioms SlotMatch.Cut.third_rectangle
