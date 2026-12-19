import Diameter.Construction.CellCoin

noncomputable section
namespace RulerInterval.Relative
open Finset Real RulerGrid
variable {n d : ℕ} {A : Finset ℕ}

def charge (n d : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ x ∈ A, if x+d < n then (1:ℝ) else 0

def hit (n d : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ x ∈ A, if x+d = n then (1:ℝ) else 0

lemma charge_le (n d : ℕ) (A : Finset ℕ) : charge n d A ≤ A.card := by
  calc
    _ ≤ ∑ _x ∈ A, (1:ℝ) := sum_le_sum fun x _ => by split <;> norm_num
    _ = _ := by simp

lemma hit_cases (n d : ℕ) (A : Finset ℕ) :
    hit n d A = 0 ∨ hit n d A = 1 := by
  unfold hit
  by_cases h : ∃ x ∈ A, x+d = n
  · obtain ⟨x,hx,rfl⟩ := h
    right
    simp [hx]
  · left
    push_neg at h
    exact sum_eq_zero fun x hx => if_neg (h x hx)

lemma charge_step (n d : ℕ) (A : Finset ℕ) :
    charge (n+1) d A = charge n d A + hit n d A := by
  unfold charge hit
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rcases lt_trichotomy (x+d) n with h|h|h
  · rw [if_pos (by omega),if_pos h,if_neg h.ne,add_zero]
  · rw [if_pos (by omega),if_neg (by omega),if_pos h,zero_add]
  · rw [if_neg (by omega),if_neg (by omega),if_neg h.ne',add_zero]

lemma insert_charge (hn : n ∉ A) (hd : 0 < d) :
    charge (n+1) d (insert n A) = charge n d A + hit n d A := by
  rw [← charge_step,charge,charge,sum_insert hn,if_neg (by omega),zero_add]

lemma insert_pairs (ha : A ⊆ range n) (hd : 0 < d) :
    (pairs (insert n A) d : ℝ) = pairs A d + hit n d A := by
  have hn : n ∉ A := fun h => (lt_irrefl n) (mem_range.mp (ha h))
  have ho : n+d ∉ insert n A := by
    simp only [mem_insert]
    rintro (h|h)
    · omega
    · have := mem_range.mp (ha h)
      omega
  rw [pairs_step _ hd,pairs_step _ hd,sum_insert hn,if_neg ho,zero_add,hit,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  by_cases h : x+d = n
  · simp [h,hn]
  · simp [h]

end RulerInterval.Relative
#print axioms RulerInterval.Relative.insert_pairs
#print axioms RulerInterval.Relative.insert_charge
