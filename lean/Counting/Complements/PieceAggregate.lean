import Counting.Complements.PieceSupport

namespace Pieces
open ComplementPairs.Stage Adjacency Orientation Finset
noncomputable section

abbrev Book (h : ℕ) := Lists ℕ (Fin (h+1))
variable {T c h j k : ℕ} {w : List ℕ}

def book (T c h : ℕ) := data (color T c) (top T c h) (bot T c h)
def logbook (T c h : ℕ) := encode (color T c) (top T c h) (bot T c h)

def agg (D : Book h) (f : Piece h → ℕ) :=
  ∑ e, ((D e).map (fun u => f (e,u))).sum

lemma agg_eq (m : List (Piece h)) (f : Piece h → ℕ) :
    agg (buckets m) f = (m.map f).sum := by
  induction m with
  | nil => simp [agg,buckets]
  | cons a m ih =>
    rcases a with ⟨k,u⟩
    have he (e : Key (Fin (h+1))) : ((buckets ((k,u)::m) e).map (fun v => f (e,v))).sum =
        (if k=e then f (k,u) else 0) + ((buckets m e).map (fun v => f (e,v))).sum := by
      by_cases h : k=e
      · subst e; simp [buckets]
      simp [buckets,h]
    unfold agg at *
    simp only [he,sum_add_distrib,List.map_cons,List.sum_cons,ih]
    simp

def part (b : Bool) (D : Book h) : Book h :=
  fun e => if side e.1 = b then D e else []

def blend (D E : Book h) : Book h :=
  fun e => if side e.1 then D e else E e

lemma agg_part (b : Bool) (D : Book h) (f : Piece h → ℕ) :
    agg (part b D) f = agg D (fun a => if side a.1.1 = b then f a else 0) := by
  apply sum_congr rfl
  intro e _
  by_cases he : side e.1 = b <;> simp [part,he,Function.comp_def]

lemma split_agg (D : Book h) (f : Piece h → ℕ) :
    agg D f = agg (part true D) f + agg (part false D) f := by
  unfold agg
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  cases he : side e.1 <;> simp [part,he]

lemma forall_lists (m : List (Piece h)) (P : Piece h → Prop) :
    (∀ e, ∀ u ∈ buckets m e, P (e,u)) ↔ ∀ a ∈ m, P a := by
  constructor
  · rintro f ⟨e,u⟩ ha
    exact f e u (List.mem_map.mpr ⟨(e,u),List.mem_filter.mpr ⟨ha,by simp⟩,rfl⟩)
  · intro f e u hu
    obtain ⟨⟨i,v⟩,hm,hv⟩ := List.mem_map.mp hu
    obtain ⟨ht,he⟩ := List.mem_filter.mp hm
    simp at he
    subst i
    exact hv ▸ f (e,v) ht

def stock (D : Book h) (z : ℕ) := agg D (fun a => a.2.count z)
def score (T c : ℕ) (D : Book h) (j k : ℕ) := agg D (charge T c j k)

lemma stock_eq (T c h : ℕ) (w : List ℕ) (z : ℕ) :
    stock (book T c h w) z = w.count z := by
  let m := (logbook T c h w).2
  have he : (m.map Prod.snd).flatten = w := (spec _ _ _ w).2.2.2
  change agg (buckets m) _ = _
  rw [agg_eq,← he]
  clear he
  generalize m = l
  induction l <;> simp [List.count_append, *]

lemma score_eq (hc : h < c) (hk : k ≤ h) (ha : AdjOk T w) (j : ℕ) :
    score T c (book T c h w) j k = row T w j k := by
  unfold score book data
  rw [agg_eq]
  exact ((word_total hk hc w j).2 ha).symm

lemma legal_eq (hc : h < c) (w : List ℕ) :
    (∀ e, ∀ u ∈ book T c h w e, good T c (e,u)) ↔ AdjOk T w :=
  (forall_lists _ _).trans (word_total (Nat.zero_le h) hc w 0).1

lemma local_book (T c h : ℕ) (w : List ℕ) :
    compatible (color T c) (top T c h) (bot T c h) (book T c h w) :=
  (local_lists _ _ _ _).mpr (spec _ _ _ w).2.2.1

end
end Pieces
#print axioms Pieces.stock_eq
#print axioms Pieces.score_eq
#print axioms Pieces.legal_eq
