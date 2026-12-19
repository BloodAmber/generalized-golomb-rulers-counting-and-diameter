import Diameter.Grid.CellInterpolation
import Foundations.PointSets

noncomputable section
namespace RulerGrid
open Finset Marks
variable {A B : Finset ℕ} {h : ℕ}

def energy (A : Finset ℕ) (u : ℕ → ℝ) :=
  ∑ x ∈ A, ∑ y ∈ A, if x < y then u (y-x) else 0

lemma energy_list (u : ℕ → ℝ) {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    energy l.toFinset u = ((differences l).map u).sum := by
  induction l with
  | nil => simp [energy,differences]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp hl
    have hn : a ∉ l.toFinset := by
      intro h
      exact lt_irrefl a (ha a (List.mem_toFinset.mp h))
    rw [List.toFinset_cons,differences,List.map_append,List.sum_append,← ih hl]
    unfold energy
    rw [sum_insert hn]
    congr 1
    · rw [sum_insert hn,if_neg (lt_irrefl _),zero_add,List.map_map]
      have hd : l.Nodup := hl.imp (fun h => ne_of_lt h)
      rw [← List.sum_toFinset _ hd]
      apply sum_congr rfl
      intro i hi
      rw [if_pos (ha i (List.mem_toFinset.mp hi))]
      rfl
    · apply sum_congr rfl
      intro i hi
      rw [sum_insert hn,if_neg (not_lt.mpr (ha i (List.mem_toFinset.mp hi)).le),zero_add]

def pairs (A : Finset ℕ) (d : ℕ) := (differences (sorted A)).count d

lemma energy_eq (A : Finset ℕ) (u : ℕ → ℝ) :
    energy A u = ((differences (sorted A)).map u).sum := by
  simpa [sorted] using energy_list u (sort_sorted_lt A)

lemma energy_count (A : Finset ℕ) (d : ℕ) :
    energy A (fun t => if t = d then 1 else 0) = (pairs A d:ℝ) := by
  rw [energy_eq,pairs]
  generalize differences (sorted A) = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.count_cons,beq_iff_eq,Nat.cast_add,
      Nat.cast_ite,Nat.cast_one,Nat.cast_zero,add_comm]

lemma regroup (A : Finset ℕ) (u : ℕ → ℝ) (S : Finset ℕ)
    (hs : ∀ x ∈ A, ∀ y ∈ A, x < y → y-x ∈ S) :
    energy A u = ∑ d ∈ S, (pairs A d:ℝ)*u d := by
  simp only [← energy_count,energy,sum_mul,ite_mul,one_mul,zero_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  by_cases h : x < y
  · simp [h,hs x hx y hy h]
  · simp [h]

def spaced (A : Finset ℕ) (h : ℕ) := ∀ x ∈ A, ∀ y ∈ A, x < y → x+h ≤ y

def cell (h s x : ℕ) := (x+s)/h

lemma strict_cell (hh : 0 < h) (ha : spaced A h) (s : ℕ) {x y : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y) : cell h s x < cell h s y := by
  have ht : (x+s+h)/h ≤ (y+s)/h := Nat.div_le_div_right (show x+s+h ≤ y+s by linarith [ha x hx y hy hxy])
  rw [Nat.add_div_right _ hh] at ht
  exact ht

lemma coarsened_count (hh : 0 < h) (ha : spaced A h) (k : ℕ) :
    ∑ s ∈ range h, (pairs (A.image (cell h s)) k:ℝ) = energy A (fun d => kernel h d k) := by
  let u := fun t : ℕ => if t = k then (1:ℝ) else 0
  have h (s : ℕ) : (pairs (A.image (cell h s)) k:ℝ) =
      ∑ x ∈ A, ∑ y ∈ A, if x < y then u (cell h s y - cell h s x) else 0 := by
    have hs : StrictMonoOn (cell h s) A := fun _ hx _ hy hxy => strict_cell hh ha s hx hy hxy
    rw [← energy_count,energy,sum_image hs.injOn]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_image hs.injOn]
    refine sum_congr rfl fun y hy => ?_
    by_cases hxy : x < y
    · rw [if_pos (hs hx hy hxy),if_pos hxy]
    · rw [if_neg (mt (hs.lt_iff_lt hx hy).mp hxy),if_neg hxy]
  simp_rw [h]
  rw [sum_comm,energy]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  by_cases hxy : x < y
  · simp only [hxy,if_true]
    have he := coarse_count hh x (y-x) u
    rw [Nat.add_sub_of_le hxy.le] at he
    exact he
  · simp [hxy]

end RulerGrid
#print axioms RulerGrid.regroup
#print axioms RulerGrid.coarsened_count
